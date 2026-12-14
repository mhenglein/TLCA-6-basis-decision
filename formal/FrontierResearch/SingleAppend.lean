import FrontierResearch.SingleLength

/-! Generate any prescribed right length. Deduce identity and exchange
for the first-parameter powers. -/
namespace FrontierResearch.SingleAppend
open T SingleWire SingleSeries SingleLength

def Reach (n m j i : Nat) := ∃ a : T (n+1), Old (rule m j) a ∧ Increases a i

theorem first (n m j : Nat) : Reach n m (j+1) ((j+1)*m+1) :=
  ⟨_,old_call (old_k _) (plug (block_linear m (j+1)) (old_k _)),initial _ _⟩

theorem up {d e : Nat} (a : Reach n m j d) (b : Reach n m j e) :
    Reach n m j (e+(j*d+1)) := by
  obtain ⟨p,h,g⟩ := a
  obtain ⟨q,f,w⟩ := b
  refine ⟨_,old_call h f,fun x => ?_⟩
  rw [show e+(j*d+1) = j*d+e+1 by omega]
  exact .push (merge (many g _ _) (w _)) (run _ _ _ _ _)

theorem down (v : Reach n m (j+1) (i+j)) : Reach n m (j+1) i := by
  obtain ⟨q,f,w⟩ := v
  refine ⟨_,old_call (old_k _) f,fun x => ?_⟩
  apply cancel (j+1)
  rw [show j+1+i = i+j+1 by omega]
  exact .push (w _) (run _ _ _ _ _)

theorem alignment (m q : Nat) :
    Nat.gcd q ((q+1)*((q+1)*m+1)+1) = Nat.gcd q (m+2) := by
  have e (v : Nat) : Nat.gcd q ((q+1)*v+1) = Nat.gcd q (v+1) := by
    rw [Nat.succ_mul,show q*v+v+1 = v+1+q*v by omega,Nat.gcd_add_mul_left_right]
  rw [e,Nat.succ_mul,show q*m+m+1+1 = m+2+q*m by omega,Nat.gcd_add_mul_left_right]

theorem every (n m j : Nat) (cop : Nat.gcd (j+1) (m+2) = 1) (i : Nat) :
    Reach n m (j+2) i :=
  SingleShift.all (fun _ => up (first n m (j+1))) (fun _ => down)
    ((alignment m (j+1)).trans cop) (first n m (j+1)) i

theorem identity (n m j : Nat) (cop : Nat.gcd (j+1) (m+2) = 1) :
    ∃ a : T (n+1), Old (rule m (j+2)) a ∧ ∀ z, Conv (a ⬝ z) z := by
  obtain ⟨p,h,w⟩ := every n m j cop 0
  exact ⟨p,h,fun z => zero (w z)⟩

theorem ramp (n m j l : Nat) :
    ∃ a : T (n+1), Old (rule m (j+1)) a ∧ Wraps a (1+l*j) := by
  induction l with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨_,old_k _,simple_k _⟩
  | succ l ih =>
    obtain ⟨p,h,w⟩ := ih
    refine ⟨_,old_call (old_k _) h,fun z => ?_⟩
    have d := w (pad (j+1) z)
    rw [← pad_add,show 1+l*j+(j+1) = (1+(l+1)*j)+1 by rw [Nat.succ_mul]; omega] at d
    exact (run _ _ _ _ _).trans ((Conv.ap d (.refl _)).trans (k_two _ _))

theorem height (n m j i : Nat)
    (available : ∀ e, (j+1) ∣ e+i → Reach n m (j+2) e) :
    ∃ a : T (n+1), Old (rule m (j+2)) a ∧ Wraps a i := by
  obtain ⟨p,h,w⟩ := ramp n m (j+1) i
  let d := 1+i*(j+1)
  have le : i+1 ≤ (j+2)*d := by
    have y := Nat.le_mul_of_pos_left d (Nat.succ_pos (j+1))
    have t : i+1 ≤ d := by unfold d; rw [Nat.mul_succ]; omega
    exact Nat.le_trans t y
  let e := (j+2)*d-(i+1)
  have div : j+1 ∣ e+i := by
    refine ⟨1+(j+2)*i,?_⟩
    have a : (j+2)*d = (j+1)*(1+(j+2)*i)+1 := by
      unfold d
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_add (j+1) 1,Nat.mul_one,
        ← Nat.mul_assoc (j+2) i (j+1),Nat.mul_comm ((j+2)*i)]
      omega
    unfold e
    omega
  obtain ⟨q,f,g⟩ := available e div
  refine ⟨_,old_call h f,fun z => ?_⟩
  have r : Added (pad ((j+2)*d) z) (e+1) (call m (j+2) p q ⬝ z) :=
    .push (g _) ((run _ _ _ _ _).trans (.ap (.ap (.refl _) (nested w z _)) (.refl _)))
  rw [show (j+2)*d = e+1+i by unfold e; omega] at r
  exact remove (e+1) i r

theorem tower (n m j : Nat) (cop : Nat.gcd (j+1) (m+2) = 1) (i : Nat) :
    ∃ a : T (n+1), Old (rule m (j+2)) a ∧ Wraps a i :=
  height n m j i (fun e _ => every n m j cop e)

theorem exchange_of (n m j : Nat) (all : ∀ e, Reach n m (j+2) e) :
    ∃ L : T (n+1) → T (n+1), Context (rule m (j+2)) L ∧
      ∀ a x, Conv (L a ⬝ x) (x ⬝ a) := by
  obtain ⟨p,h,w⟩ := height n m j (m+1) (fun e _ => all e)
  refine ⟨_,nest (call_context _ _ h) (block_linear _ _),fun a x => ?_⟩
  obtain ⟨z,r,e⟩ := stock m (j+1) (pad ((j+2)*(m+1)) x) a p
  have t := (Conv.ap (Conv.ap (.refl (block m (j+2) a)) (nested w x (j+2))) (.refl p)).trans e
  exact (run _ _ _ _ _).trans (t.trans (.ap (zero (cancel _ 0 r)) (.refl _)))

theorem exchange (n m j : Nat) (cop : Nat.gcd (j+1) (m+2) = 1) :
    ∃ L : T (n+1) → T (n+1), Context (rule m (j+2)) L ∧
      ∀ a x, Conv (L a ⬝ x) (x ⬝ a) :=
  exchange_of n m j (every n m j cop)

end FrontierResearch.SingleAppend

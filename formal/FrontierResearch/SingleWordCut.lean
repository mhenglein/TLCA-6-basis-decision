import FrontierResearch.SingleWordPhase

/-! Erase any positive number of leading slots and preserve the following list. Added operands after the list and their number need no information about its contents. -/
namespace FrontierResearch.SingleWordCut
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList

open SingleWordPhase
open SingleLength (Added merge before)
open SingleLine (Valid)
variable {s : Spec} {a p : T 1} {l t : Terms}

def Ahead (a : T 1) (n : Nat) (t : Terms) :=
  ∀ x, ∃ y, Added x n y ∧ Conv (a ⬝ x) (app y t)

theorem init (w : Writes a (l ++ t)) : Ahead a l.length t := by
  intro x
  have h := w x
  rw [append] at h
  exact ⟨_,count _ _,h⟩

theorem grow (v : Gain s p b) (e : Ahead a n t) (g : 1 ≤ n) :
    Ahead (W s (U s) (W s (U s ⬝ p) a)) (n+b)
      (t ++ copies (U s ⬝ p) (R s) ++ copies (U s) (R s)) := by
  intro x
  obtain ⟨y,i,z⟩ := e (phase s p x)
  have d : Added x (n+b) y := by
    cases n with
    | zero => contradiction
    | succ n => exact trigger v i
  refine ⟨y,d,(runW s _ _ x).trans ?_⟩
  exact SingleList.take ((runW s _ _ _).trans (SingleList.take z _)) _

theorem repeatGrow (v : Setup s) (o : Good s a) (h : Ahead a n t)
    (g : 1 ≤ n) (m i : Nat) (u : i ≤ m) :
    ∃ b r, Good s b ∧ r.length = m*(R s+R s) ∧
      Ahead b (n+m*small v+i) (t ++ r) := by
  induction m generalizing i with
  | zero =>
    have e : i=0 := by omega
    rw [e,Nat.zero_mul,Nat.zero_mul]
    exact ⟨a,[],o,rfl,by rw [List.append_nil];exact h⟩
  | succ m ih =>
    obtain ⟨j,k,f,q,rfl⟩ := sum m i u
    obtain ⟨b,r,d,e,w⟩ := ih j f
    obtain ⟨p,y,z⟩ := choices v k q
    refine ⟨_,(r ++ copies (U s ⬝ p) (R s)) ++ copies (U s) (R s),
      allowed (old_u _) (allowed (old_ap (old_u _) y) d),?_,?_⟩
    · rw [List.length_append,List.length_append,e,size,size,Nat.succ_mul];omega
    · rw [← List.append_assoc,← List.append_assoc,Nat.succ_mul,
        show n+(m*small v+small v)+(j+k) = n+m*small v+j+(small v+k) by omega]
      exact grow z w (by omega)

theorem wrap (v : Setup s) (a x : T 1) (i : Nat) :
    Conv (SingleWordDepth.route s a i ⬝ x)
      (app (a ⬝ pad ((v.d+1)*i) x) (copies k (i*R s))) := by
  induction i generalizing x with
  | zero => rw [Nat.mul_zero,Nat.zero_mul];exact .refl _
  | succ i ih =>
    rw [Nat.mul_succ,Nat.succ_mul i (R s),SingleList.split,SingleLength.pad_add,append]
    exact (runW s k _ x).trans (lift
      ((Conv.ap (.refl _) (padK v.balance x)).trans (ih _)) _)

theorem cut (v : Setup s) (n : Nat) (g : 1 ≤ n) :
    ∃ k, ∀ {a l t}, Good s a → Writes a (l ++ t) → l.length=n →
      ∃ b r, Good s b ∧ r.length=k ∧ Writes b (t ++ r) := by
  obtain ⟨i,m,h,e⟩ := congruence (v.d+1) (n+v.d*small v) (Nat.succ_pos _)
  refine ⟨v.d*(R s+R s)+m*R s,?_⟩
  intro a l t o w eq
  have j := init w
  rw [eq] at j
  obtain ⟨b,r,d,f,u⟩ := repeatGrow v o j g v.d i (by omega)
  rw [e] at u
  refine ⟨_,r ++ copies k (m*R s),SingleWordDepth.old d m,by rw [List.length_append,f,size],fun x => ?_⟩
  obtain ⟨y,p,z⟩ := u (pad ((v.d+1)*m) x)
  rw [← List.append_assoc,append]
  exact (wrap v b x m).trans (lift (z.trans (lift (SingleTail.finish p) _)) _)

end FrontierResearch.SingleWordCut

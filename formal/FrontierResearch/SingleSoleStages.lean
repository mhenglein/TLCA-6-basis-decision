import FrontierResearch.SingleSoleLast

/-! Arbitrary older parameters. A stage list acts on the receiver input and leaves one argument per stage. -/
namespace FrontierResearch.SingleSoleStages
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleBlankBase (Layers)
open SingleTail (shift)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleSoleBase (Data)
open SingleSoleFire (one)
variable {F G : T (n+1) → T (n+1)}

def Can (s : Spec) (F : T (n+1) → T (n+1)) (l : Nat) :=
  ∀ {b}, Old (row s) b → ∃ p, Old (row s) p ∧ ∀ x, Added (b ⬝ F x) l (p ⬝ x)

theorem empty (s : Spec) : Can (n := n) s id 0 :=
  fun h => ⟨_,h,fun _ => .same (.refl _)⟩

theorem stage (c : Data s) {a : T (n+1)} (h : Old (row s) a) :
    Can s (fun x => spell a x s.w) 1 := by
  intro b g
  refine ⟨_,allowed h g,fun x => ?_⟩
  have r := give s a b x
  rw [one c] at r
  exact r

theorem chain (u : Can s F i) (v : Can s G j) :
    Can s (fun x => G (F x)) (i+j) := by
  intro a o
  obtain ⟨b,r,g⟩ := v o
  obtain ⟨p,l,h⟩ := u r
  rw [Nat.add_comm i j]
  exact ⟨p,l,fun x => merge (g _) (h _)⟩

theorem change (u : Can s F i) (h : ∀ x, Conv (F x) (G x)) : Can s G i := by
  intro a o
  obtain ⟨p,w,g⟩ := u o
  exact ⟨p,w,fun x => shift (.ap (.refl _) (h x)) (g x)⟩

theorem padding (c : Data s) (m : Nat) :
    Can (n := n) s (pad ((c.d+1)*m)) m := by
  induction m with
  | zero => rw [Nat.mul_zero];exact empty s
  | succ m ih =>
    rw [Nat.mul_succ]
    apply change (chain ih (stage c (old_k _)))
    intro x
    rw [Nat.add_comm ((c.d+1)*m),pad_add]
    exact padK c.balance _

def More (F : T (n+1) → T (n+1)) (q : Nat) :=
  ∀ {x y i}, Added (F x) i y → 1 ≤ i → Added x (i+q) y

def Gain (s : Spec) (n q : Nat) :=
  ∃ F : T (n+1) → T (n+1), ∃ l, Can s F l ∧ More F q

theorem join (a : Gain s n i) (b : Gain s n j) : Gain s n (i+j) := by
  obtain ⟨_,_,u,g⟩ := a
  obtain ⟨_,_,v,h⟩ := b
  refine ⟨_,_,chain u v,fun {x y l} e r => ?_⟩
  rw [show l+(i+j)=l+j+i by omega]
  exact g (h e r) (by omega)

theorem none (s : Spec) (n : Nat) : Gain s n 0 :=
  ⟨_,_,empty _,fun e _ => e⟩

theorem copies (a : Gain s n i) (l : Nat) : Gain s n (l*i) := by
  induction l with
  | zero => rw [Nat.zero_mul];exact none _ _
  | succ l ih => rw [Nat.succ_mul];exact join ih a

theorem less (c : Data s) (a : Gain s n (c.d+1+i)) : Gain s n i := by
  obtain ⟨_,_,u,h⟩ := a
  have k : Can (n := n) s (pad ((c.d+1)*1)) 1 := padding c 1
  rw [Nat.mul_one] at k
  refine ⟨_,_,chain k u,fun {x y l} e r => ?_⟩
  have t := h e r
  rw [show l+(c.d+1+i)=c.d+1+(l+i) by omega] at t
  exact cancel _ _ t

end FrontierResearch.SingleSoleStages

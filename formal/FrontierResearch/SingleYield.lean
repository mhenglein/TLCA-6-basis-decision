import FrontierResearch.SingleFreeze
import FrontierResearch.SingleArity

/-! Head exposure with a lower bound on the number of operands. The supplied operands are arbitrary raw terms. -/
namespace FrontierResearch.SingleYield
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

def Arrive (c : Row) (p z : Raw) (d : Nat) :=
  ∃ l, d ≤ List.length l ∧ Path c p (stack z l)

def Good (c : Row) (p : Raw) := ∀ z y w, Arrive c (p ⋄ z ⋄ y ⋄ w) z 1
def Kind (c : Row) (p : Raw) := Good c p ∨ Path c p .u

theorem lift (h : Path c p q) (l : List Raw) : Path c (stack p l) (stack q l) := by
  induction h with
  | done => exact .done
  | more m _ ih => exact .more (stack_step m _) ih

theorem ap (h : Path c p q) (v : Raw) : Path c (p ⋄ v) (q ⋄ v) := lift h [v]

theorem early (s : Path c p q) (u : Arrive c q z d) : Arrive c p z d := by
  obtain ⟨l,a,e⟩ := u
  exact ⟨l,a,SingleArity.trans s e⟩

theorem lower (u : Arrive c p z j) (h : d ≤ j) : Arrive c p z d := by
  obtain ⟨l,a,e⟩ := u
  exact ⟨l,Nat.le_trans h a,e⟩

theorem afterwards (s : Arrive c p z d) (l : List Raw) :
    Arrive c (stack p l) z (d+l.length) := by
  obtain ⟨t,a,e⟩ := s
  exact ⟨t++l,by rw [List.length_append]; omega,by rw [stack_append]; exact lift e _⟩

theorem more (a : Arrive c p (stack z t) d) : Arrive c p z (t.length+d) := by
  obtain ⟨l,u,s⟩ := a
  exact ⟨t++l,by rw [List.length_append]; omega,by rw [stack_append];exact s⟩

theorem now (z : Raw) (l : List Raw) (h : n ≤ l.length) : Arrive c (stack z l) z n :=
  ⟨_,h,.done⟩

theorem applyGood (g : Good c p) (z : Raw) (l : List Raw) (b : 2 ≤ l.length) :
    Arrive c (stack (p ⋄ z) l) z (l.length-1) := by
  match l with
  | [] | [_] => contradiction
  | a :: x :: t => exact lower (afterwards (g z a x) t) (by rw [List.length_cons,List.length_cons];omega)

theorem back (v : Step c p q) (h : Kind c q) : Kind c p := by
  rcases h with a | g
  · exact .inl (fun z y w => early (.more (.left (.left (.left v))) .done) (a z y w))
  · exact .inr (.more v g)

theorem noBare (a : Arrive c p X 1) (s : Path c p X) : False := by
  obtain ⟨l,b,g⟩ := a
  have q := SingleArity.agree g s (remains l rfl) rfl
  match l with
  | [] => contradiction
  | h :: t => exact nonempty X h t q

theorem goodK (c : Row) : Good c .k :=
  fun _ _ w => ⟨[w],Nat.le_refl _,.more (.left .k) .done⟩

end FrontierResearch.SingleYield

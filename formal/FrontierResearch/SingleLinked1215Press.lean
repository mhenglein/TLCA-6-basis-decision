import FrontierResearch.SingleLinked1215Peak

/-! Apply a certified operator to one argument in Wall. The alternative
to a return or a blocked activation needs neutrality on the target. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleRightFilter (Guard)

/-- Build from x by reverse head steps and inserting equal-length
walks through terminal triples. Preserve both lists and the cost. -/
inductive Fold : Raw → Raw → List Raw → List Raw → Nat → Prop
  | here {x : Raw} {e : List Raw} : Fold x x e e 0
  | step {x p q : Raw} {e s : List Raw} {i : Nat} :
      Step rule p q → Fold x q e s i → Fold x p e s (i+1)
  | lift {x p : Raw} {e s r : List Raw} {i j : Nat} :
      Fold (R x) p e s i → EvenWalk x s r j → Fold x p e r (i+j)
  | join {x y p : Raw} {e s r : List Raw} {i j : Nat} :
      Fold y p e s i → Fold x y s r j → Fold x p e r (i+j)

theorem foldWall (u : Fold x p e s i) (h : Wall t x) : Wall t p := by
  induction u with
  | here => exact h
  | step s _ ih => exact .step s (ih h)
  | lift _ _ ih => exact ih (.arg h)
  | join _ _ h₁ h₂ => exact h₁ (h₂ h)

theorem foldOn (u : Fold x p e s i) (a : On rule x s m) : On rule p e (i+m) := by
  induction u generalizing m with
  | here => rw [Nat.zero_add];exact a
  | step d _ ih =>
    rw [Nat.add_right_comm];exact SingleFollow.push d (ih a)
  | lift _ w ih =>
    obtain ⟨_,_,v,_⟩ := w
    rw [Nat.add_assoc]
    exact ih (along v a)
  | join _ _ h₁ h₂ => rw [Nat.add_assoc];exact h₁ (h₂ a)

theorem walkPositive (w : Walk rule a b x tri thd s r i) (l : s.length=r.length) : 0<i := by
  cases w with
  | left h => cases h;apply False.elim;rw [List.length_cons] at l;omega
  | right f h => cases f <;> omega

theorem press (no : ¬Earn N) (free : ¬Encounter N) (b : i≤N)
    (u : Peak x p (z::e) s i) (a : On rule x s m) (h : Wall t z) :
    Wall t (p ⋄ z) ∨ Fold x (p ⋄ z) e s i := by
  induction i using Nat.strongRecOn generalizing p x z e s m with
  | ind i ih =>
    cases u with
    | step d g =>
      rcases ih _ (by omega) (by omega) g a h with f|v
      · exact .inl (.step (.left d) f)
      exact .inr (.step (.left d) v)
    | k => exact .inr (.step .k .here)
    | u => exact .inl (.u h)
    | @pair _ d b' _ _ mid _ f j g len w =>
      have atD : On rule (d ⋄ z) mid (j+m) := .left (summit w a)
      have pb := (peaks no free).1 (by omega) g atD (by rw [List.length_cons,len])
      rcases ih _ (by omega) (by omega) pb atD (Wall.arg h) with blocked|top
      · exact .inl (.step fire blocked)
      rcases ih _ (by omega) (by omega) w a h with blocked|bot
      · exact .inl (.step fire (foldWall top blocked))
      exact .inr (.step fire (.join top bot))
    | lift f w =>
      obtain ⟨_,_,v,eq⟩ := w
      have := walkPositive v eq
      rcases ih _ (by omega) (by omega) f (along v a) h with u|p
      · exact .inl u
      exact .inr (.lift p ⟨_,_,v,eq⟩)

end FrontierResearch.SingleLinked1215

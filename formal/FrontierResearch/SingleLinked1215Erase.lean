import FrontierResearch.SingleLinked1215Press

/-! Change a blocked argument arbitrarily. The active side is fixed.
A maximal certificate which can use that stack forces erasure of the
first external operand in all the indicated variants. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

variable {p' q' a' b' x' : Raw}

inductive Change (t : Raw) : Raw → Raw → Prop
  | same (p : Raw) : Change t p p
  | wall {p q : Raw} : Wall t p → Change t p q
  | pair {a a' b b' : Raw} :
      Change t a a' → Change t b b' → Change t (a ⋄ b) (a' ⋄ b')
  | sync {p q a b : Raw} :
      Step rule p a → Step rule q b → Change t a b → Change t p q

theorem Change.erased {b' : Raw} (h : Change t a a') :
    Change t (.k ⋄ a ⋄ b) (.k ⋄ a' ⋄ b') := .sync .k .k h

theorem atPair (u : Change t (p ⋄ x) q) (ne : ∀ {r}, Step rule (p ⋄ x) r → False) :
    Wall t (p ⋄ x) ∨ ∃ p' x', q=p' ⋄ x' ∧ Change t p p' ∧ Change t x x' := by
  cases u with
  | same => exact .inr ⟨_,_,rfl,.same _,.same _⟩
  | pair f g => exact .inr ⟨_,_,rfl,f,g⟩
  | wall h => exact .inl h
  | sync d => exact (ne d).elim

theorem atU2 (u : Change t (.u ⋄ a ⋄ b) q) :
    Wall t (.u ⋄ a ⋄ b) ∨
      ∃ a' b', q=.u ⋄ a' ⋄ b' ∧ Change t a a' ∧ Change t b b' := by
  rcases atPair u stuckU with h|⟨_,_,rfl,l,r⟩
  · exact .inl h
  rcases atPair l nu with h|⟨_,_,rfl,f,g⟩
  · exact .inl (.arg h)
  cases f with
  | same => exact .inr ⟨_,_,rfl,g,r⟩
  | wall h => exact .inl (.arg (.arg h))
  | sync d => cases d

theorem atK1 (u : Change t (.k ⋄ a) q) :
    Wall t (.k ⋄ a) ∨ ∃ a', q=.k ⋄ a' ∧ Change t a a' := by
  rcases atPair u stuckK with h|⟨_,_,rfl,l,r⟩
  · exact .inl h
  cases l with
  | same => exact .inr ⟨_,rfl,r⟩
  | wall h => exact .inl (.arg h)
  | sync d => cases d

theorem changeStep (s : Step rule p q) (u : Change t p p') :
    Wall t p ∨ ∃ q', Step rule p' q' ∧ Change t q q' := by
  induction u generalizing q with
  | same => exact .inr ⟨_,s,.same _⟩
  | wall h => exact .inl h
  | sync d f g =>
    cases SingleSuffix.unique d s
    exact .inr ⟨_,f,g⟩
  | pair l r left _ =>
    cases s with
    | left d =>
      rcases left d with h|⟨_,v,f⟩
      · exact .inl (.arg h)
      exact .inr ⟨_,.left v,.pair f r⟩
    | k =>
      rcases atK1 l with h|⟨_,rfl,g⟩
      · exact .inl (.arg h)
      exact .inr ⟨_,.k,g⟩
    | u =>
      rcases atU2 l with h|⟨_,_,rfl,f,g⟩
      · exact .inl (.arg h)
      exact .inr ⟨_,fire,.pair (.pair g (.pair f r)) (.pair r (.pair r r))⟩

def Erases (p : Raw) := ∀ {x e r i}, Pass rule p x e r i → False

theorem eraseWall (no : ¬Earn N) (free : ¬Encounter N) (b : i≤N)
    (u : Peak x p (z::e) s i) (a : On rule x s m) (h : Wall t z)
    (clear : ¬ Wall t (p ⋄ z)) (v : Change t p p') : Erases p' := by
  induction i using Nat.strongRecOn generalizing p p' x z e s m with
  | ind i ih =>
    cases u with
    | step d g =>
      rcases changeStep d v with bad|⟨_,d',w⟩
      · exact (clear (.arg bad)).elim
      intro _ _ _ _ pass
      obtain ⟨_,_,f⟩ := needed d' pass
      exact ih _ (by omega) (by omega) g a h (fun y => clear (.step (.left d) y)) w f
    | k =>
      rcases atK1 v with bad|⟨_,rfl,_⟩
      · exact (clear (.arg bad)).elim
      exact fun f => excludes ⟨_,.done⟩ f
    | u => exact (clear (.u h)).elim
    | @pair _ d b' _ _ mid _ f j g len w =>
      rcases atU2 v with bad|⟨d',c',rfl,k,l⟩
      · exact (clear (.arg bad)).elim
      have atD : On rule (d ⋄ z) mid (j+m) := .left (summit w a)
      have pb := (peaks no free).1 (by omega) g atD (by rw [List.length_cons,len])
      have un : ¬Wall t (b' ⋄ (d ⋄ z) ⋄ R z) := fun v => clear (.step fire v)
      rcases press no free (by omega) pb atD (.arg h) with bad|top
      · exact (un bad).elim
      have dx : Erases d' := fun g => ih _ (by omega) (by omega) w a h (fun v => un (foldWall top v)) k g
      intro x e r n pass
      cases casesPass pass with
      | step d => exact stuckU d
      | inner _ y => exact dx y
      | endBlock f _ =>
        exact ih _ (by omega) (by omega) pb atD (.arg h) un (.pair l (.pair k (.wall h))) f
    | lift f w =>
      obtain ⟨_,_,q,eq⟩ := w
      have := walkPositive q eq
      intro _ _ _ _ g
      exact ih _ (by omega) (by omega) f (along q a) h clear v g

end FrontierResearch.SingleLinked1215

import FrontierResearch.SingleLinked1215Soft

/-! Transport of activations, neutral walks and peaks under operational preparation. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

variable {e' : List Raw} {p' : Raw}

theorem softAct (v : Soft p p') (u : On rule p e n)
    (es : SoftList e e') : ∃ j, j≤n ∧ On rule p' e' j := by
  induction v generalizing e e' n with
  | k | u => cases u
  | name =>
    cases u with
    | hit g => exact ⟨_,Nat.le_refl _,.hit ((softLen es).symm.trans g)⟩
  | step d _ ih =>
    obtain ⟨_,rfl,a⟩ := take d u
    obtain ⟨_,b,h⟩ := ih a es
    exact ⟨_,by omega,h⟩
  | drop form _ ih =>
    rcases parts u with g|⟨_,_,_,_,_,act⟩
    · rcases parts g with h|⟨_,_,_,rfl,w,act⟩
      · exact (noU ⟨_,_,h⟩).elim
      cases casesPass w with
      | step d => cases d
      | u h =>
        obtain ⟨_,eq⟩ := formPeel form h
        cases eq
        obtain ⟨_,b,y⟩ := ih act es
        exact ⟨_,by omega,y⟩
    exact (formDead form ⟨_,_,act⟩).elim
  | pair f g left right =>
    rcases parts u with h|⟨_,_,_,rfl,v,h⟩
    · obtain ⟨_,b,y⟩ := left h (.cons g es)
      exact ⟨_,b,.left y⟩
    obtain ⟨_,_,v',s,l⟩ := softPass v f g es
    obtain ⟨_,b,y⟩ := right h s
    exact ⟨_,by omega,.right v' y⟩

theorem softAfter (v : Soft p p') : After rule p p' := by
  intro e n h
  obtain ⟨_,b,g⟩ := softAct v h (softId _)
  exact ⟨_,_,b,g⟩

theorem softR (v : Soft p p') : Soft (R p) (R p') :=
  .pair v (.pair v v)

theorem softEven (v : Soft p p') (u : EvenWalk p e r i)
    (es : SoftList e e') :
    ∃ s j, EvenWalk p' e' s j ∧ SoftList r s ∧ j≤i := by
  obtain ⟨a,b,h,g⟩ := u
  have small : SoftSmaller (i+1) := fun _ f x y s => softPass f x y s
  obtain ⟨_,_,w,s,l⟩ :=
    softWalk small (Nat.lt_succ_self i) h (softRefl a) (softRefl b) v es
  exact ⟨_,_,⟨_,_,w,(softLen es).symm.trans (g.trans (softLen s))⟩,s,l⟩

theorem softPeak (h : Peak x p e r i) (es : SoftList e e') :
    ∃ s j, Peak x p e' s j ∧ SoftList r s ∧ j≤i := by
  induction h generalizing e' with
  | step d _ ih =>
    obtain ⟨_,_,g,w,l⟩ := ih es
    exact ⟨_,_,.step d g,w,by omega⟩
  | k =>
    cases es with
    | cons _ tail => exact ⟨_,_,.k,tail,Nat.le_refl _⟩
  | u f eq =>
    cases es with
    | cons y zs =>
      cases zs with
      | cons z ts =>
        obtain ⟨_,_,g,w,l⟩ := softPass f y (.pair (softRefl _) z) (.cons (softR z) ts)
        exact ⟨_,_,.u g ((softLen w).symm.trans (eq.trans (softLen ts))),.cons z w,by omega⟩
  | pair f eq _ ih =>
    cases es with
    | cons y ts =>
      obtain ⟨_,_,g,w,l⟩ := softPass f (softRefl _) (.pair (softRefl _) y)
        (.cons (softR y) ts)
      obtain ⟨_,_,v,z,b⟩ := ih (.cons y w)
      exact ⟨_,_,.pair g ((softLen w).symm.trans (eq.trans (softLen ts))) v,z,by omega⟩
  | lift _ w ih =>
    obtain ⟨_,_,g,u,l⟩ := ih es
    obtain ⟨_,_,v,z,b⟩ := softEven (softRefl _) w u
    exact ⟨_,_,.lift g v,z,by omega⟩

end FrontierResearch.SingleLinked1215

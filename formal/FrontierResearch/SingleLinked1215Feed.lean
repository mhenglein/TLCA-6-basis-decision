import FrontierResearch.SingleLinked1215SoftAct

/-! Preparing stacks successively. Incoming neutral walks need not
finish on literally unchanged operands, so we keep the relation explicitly. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


inductive Revised : List Raw → List Raw → Prop
  | refl {e : List Raw} : Revised e e
  | next {e s r : List Raw} : Revised e s → SoftList s r → Revised e r

variable {e' : List Raw}

theorem reviseLen (u : Revised e e') : e.length=e'.length := by
  induction u with
  | refl => rfl
  | next _ h ih => exact ih.trans (softLen h)

theorem reviseAct (u : On rule x e i) (g : Revised e e') :
    ∃ j, j≤i ∧ On rule x e' j := by
  induction g with
  | refl => exact ⟨_,Nat.le_refl _,u⟩
  | next _ h ih =>
    obtain ⟨_,le,v⟩ := ih
    obtain ⟨_,lo,w⟩ := softAct (softRefl _) v h
    exact ⟨_,by omega,w⟩

theorem revisePass (u : Pass rule p x e s i) (g : Revised e e') :
    ∃ s' j, Pass rule p x e' s' j ∧ Revised s s' ∧ j≤i := by
  induction g with
  | refl => exact ⟨_,_,u,.refl,Nat.le_refl _⟩
  | next _ h ih =>
    obtain ⟨_,_,v,d,le⟩ := ih
    obtain ⟨_,_,w,f,lo⟩ := softPass v (softRefl _) (softRefl _) h
    exact ⟨_,_,w,.next d f,by omega⟩

theorem reviseEven (u : EvenWalk p e s i) (g : Revised e e') :
    ∃ s' j, EvenWalk p e' s' j ∧ Revised s s' ∧ j≤i := by
  induction g with
  | refl => exact ⟨_,_,u,.refl,Nat.le_refl _⟩
  | next _ h ih =>
    obtain ⟨_,_,v,d,le⟩ := ih
    obtain ⟨_,_,w,f,lo⟩ := softEven (softRefl _) v h
    exact ⟨_,_,w,.next d f,by omega⟩

/-- One or two walks to a prepared version of the indicated list. -/
def Feed (p : Raw) (s : List Raw) (n : Nat) :=
  ∃ l r i, i≤n ∧ EvenWalk p l r i ∧ Revised s r

def Feed2 (p : Raw) (s : List Raw) (n : Nat) :=
  ∃ e l r i j, i+j≤n ∧ EvenWalk (R p) e l i ∧ EvenWalk p l r j ∧ Revised s r

theorem feedOne (u : Feed2 p s n) : Feed p s n := by
  obtain ⟨_,_,_,_,_,le,_,w,f⟩ := u
  exact ⟨_,_,_,by omega,w,f⟩

theorem feedLive (u : Feed p s n) (a : On rule p s m) : Live rule (R p) := by
  obtain ⟨_,_,_,_,w,f⟩ := u
  obtain ⟨_,_,g⟩ := reviseAct a f
  exact walkLive w g

theorem feedSoft (u : Feed p s n) (g : Soft p q) : Feed q s n := by
  obtain ⟨_,_,_,le,w,f⟩ := u
  obtain ⟨_,_,h,t,b⟩ := softEven g w (softId _)
  exact ⟨_,_,_,by omega,h,.next f t⟩

theorem feedSoft2 (u : Feed2 p s n) (g : Soft p q) : Feed2 q s n := by
  obtain ⟨_,_,_,_,_,le,v,w,f⟩ := u
  obtain ⟨_,_,a,b,c⟩ := softEven (softR g) v (softId _)
  obtain ⟨_,_,h,t,d⟩ := softEven g w b
  exact ⟨_,_,_,_,_,by omega,a,h,.next f t⟩

theorem feedLift (u : Feed (R p) e n) (w : EvenWalk p e s i) : Feed2 p s (n+i) := by
  obtain ⟨_,_,_,le,v,f⟩ := u
  obtain ⟨_,_,h,g,b⟩ := reviseEven w f
  exact ⟨_,_,_,_,_,by omega,v,h,g⟩

theorem feedGrow (u : Feed p s n) (le : n≤i) : Feed p s i := by
  obtain ⟨_,_,_,b,w,f⟩ := u
  exact ⟨_,_,_,by omega,w,f⟩

theorem feedGrow2 (u : Feed2 p s n) (le : n≤i) : Feed2 p s i := by
  obtain ⟨_,_,_,_,_,b,a,w,f⟩ := u
  exact ⟨_,_,_,_,_,by omega,a,w,f⟩

/-- Like a fold, but operational preparation is allowed at zero
accounted cost. This is an upper bound only, never an exact price. -/
inductive SoftFold : Raw → Raw → List Raw → List Raw → Nat → Prop
  | here {x : Raw} {e : List Raw} : SoftFold x x e e 0
  | prep {x p : Raw} {e : List Raw} : Soft p x → SoftFold x p e e 0
  | step {x p q : Raw} {e s : List Raw} {i : Nat} :
      Step rule p q → SoftFold x q e s i → SoftFold x p e s (i+1)
  | lift {x p : Raw} {e s r : List Raw} {i j : Nat} :
      SoftFold (R x) p e s i → EvenWalk x s r j → SoftFold x p e r (i+j)
  | join {x y p : Raw} {e s r : List Raw} {i j : Nat} :
      SoftFold y p e s i → SoftFold x y s r j → SoftFold x p e r (i+j)
  | bound {x p : Raw} {e s : List Raw} {i j : Nat} :
      SoftFold x p e s i → i≤j → SoftFold x p e s j

theorem deliver (v : SoftFold x p e s i) (u : Feed p e n) : Feed x s (n+i) := by
  induction v generalizing n with
  | here => exact u
  | prep f => exact feedSoft u f
  | step d _ ih => exact feedGrow (ih (feedSoft u (.step d (softRefl _)))) (by omega)
  | lift _ w ih => exact feedGrow (feedOne (feedLift (ih u) w)) (by omega)
  | join _ _ left right => exact feedGrow (right (left u)) (by omega)
  | bound _ _ ih => exact feedGrow (ih u) (by omega)

theorem deliver2 (v : SoftFold x p e s i) (u : Feed2 p e n) : Feed2 x s (n+i) := by
  induction v generalizing n with
  | here => exact u
  | prep f => exact feedSoft2 u f
  | step d _ ih => exact feedGrow2 (ih (feedSoft2 u (.step d (softRefl _)))) (by omega)
  | lift h w _ => exact feedGrow2 (feedLift (deliver h (feedOne u)) w) (by omega)
  | join _ _ left right => exact feedGrow2 (right (left u)) (by omega)
  | bound _ _ ih => exact feedGrow2 (ih u) (by omega)

end FrontierResearch.SingleLinked1215

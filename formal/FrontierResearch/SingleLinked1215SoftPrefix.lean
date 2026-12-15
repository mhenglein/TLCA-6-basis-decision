import FrontierResearch.SingleLinked1215DeadContact

/-! Stability of the no-contact condition under stack preparation.
With this condition a supplied member of the K cycle survives cancellation. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


theorem reviseTier (h : Tier t r k) (v : Revised r s) : Tier t s k := by
  induction v with
  | refl => exact h
  | next _ g ih =>
    obtain ⟨_,_,_,_,le,u,a⟩ := ih
    obtain ⟨_,_,w,f,b⟩ := softPeak u g
    obtain ⟨_,_,act⟩ := softAct (softRefl _) a f
    exact ⟨_,_,_,_,by omega,w,act⟩

def NoMeet (t : Raw) (r : List Raw) (k N : Nat) :=
  ∀ {s y e l o i j}, Revised r s → i+j+k<N → EvenWalk y e o i → Pending t s l y o j → False

theorem noMeetNext (u : NoMeet t r k N) (v : SoftList r s) : NoMeet t s k N := by
  intro d _ _ _ _ _ _ rev lt h g
  have f : Revised r d := by
    clear lt h g
    induction rev with
    | refl => exact .next .refl v
    | next _ h ih => exact .next ih h
  exact u f lt h g

theorem quietSecond (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (h : SecondCase x z N) (lt : i<N)
    (u : Pass rule (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z) e r i) (len : e.length=r.length)
    (a : On rule (.u ⋄ x ⋄ z) r m) (clock : ahead (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z)) :
    NoMeet (Q (.u ⋄ x ⋄ z)) e i N := by
  intro _ _ _ _ _ _ _ rev price w g
  rcases alternative no free quiet h lt u len a clock with triple|tier
  · have ready : Ready (.u ⋄ x ⋄ z) (.u ⋄ x ⋄ z) N :=
      ⟨clock,h.ready.live,fun st => mayEscape ⟨_,_,.right u a⟩ st,_,_,_,_,
        by omega,u,Nat.le_of_eq len.symm,a⟩
    exact deadContact no free quiet ⟨_,_,a⟩ triple ready
      (formDead (shrinkK (prepareR (pack h.ret)) h.form)) (by omega) w g
  exact noExtended no free ⟨_,_,_,_,_,_,_,_,_,price,w,g,reviseTier tier rev⟩

theorem softPrefix {D : List Raw} (no : ¬Earn N) (free : ¬Encounter N)
    (stop : NoMeet t D k N) (le : i+j+k<N)
    (u : Peak y p (z::(l ++ w::e)) s i) (v : Pending t D l y s j) (h : Kite w) :
    ∃ r, s=l ++ w::r ∧ SoftFold (stack y l ⋄ w) (stack (p ⋄ z) l ⋄ w) e r i := by
  induction i using Nat.strongRecOn generalizing p y z l e s j with
  | ind i ih =>
    generalize shape : l ++ w :: e = ls at u
    cases u with
    | step d g =>
      subst ls
      have st := Step.left (stack_step (.left d (r:=z)) l) (r:=w)
      obtain ⟨_,eq,f⟩ := ih _ (by omega) (by omega) g v
      exact ⟨_,eq,.step st f⟩
    | k => cases shape;exact ⟨_,rfl,.step (.left (stack_step .k l)) .here⟩
    | @u _ _ a' _ _ _ f len =>
      obtain ⟨_,a⟩ := pendingOn v
      have b := (peaks no free).1 (by omega) f (.left a) (by rw [List.length_cons,len])
      cases l with
      | nil =>
        cases shape
        exact ⟨_,rfl,.step fire (softPress no free (by omega) b (.left a) (kiteR h))⟩
      | cons x l =>
        cases shape
        have st := Step.left (stack_step (fire (a:=y) (b:=z) (t:=a')) l) (r:=w)
        obtain ⟨_,eq,g⟩ := ih _ (by omega) (by omega) b (.applied v)
        exact ⟨_,congrArg (List.cons a') eq,.step st g⟩
    | @pair _ d b _ _ mid _ f j' g len c =>
      subst ls
      have next := Pending.prepaid c v
      obtain ⟨_,a⟩ := pendingOn next
      have up := (peaks no free).1 (by omega) g a (by rw [List.length_cons,len])
      have st := Step.left (stack_step (fire (a:=d) (b:=b) (t:=z)) l) (r:=w)
      obtain ⟨_,eq₀,upper⟩ := ih _ (by omega) (by omega) up next
      rw [eq₀] at c
      obtain ⟨_,eq,lower⟩ := ih j' (by omega) (by omega) c v
      exact ⟨_,eq,.step st (.join upper lower)⟩
    | lift _ f => exact (stop .refl (by omega) f v).elim

end FrontierResearch.SingleLinked1215

import FrontierResearch.SingleLinked1215Feed

/-! Pressing and cancelling against a member of the K cycle.
There is no wall test in these lemmas. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


theorem softPress (no : ¬Earn N) (free : ¬Encounter N) (b : i≤N)
    (u : Peak x p (z::e) s i) (a : On rule x s m) (h : Kite z) :
    SoftFold x (p ⋄ z) e s i := by
  induction i using Nat.strongRecOn generalizing p x z e s m with
  | ind i ih =>
    cases u with
    | step d g => exact .step (.left d) (ih _ (by omega) (by omega) g a h)
    | k => exact .step .k .here
    | u f _ =>
      have form := kitePass h f
      obtain ⟨_,eq⟩ := formPeel form f
      cases eq
      exact .bound (.prep (.drop form (softRefl _))) (Nat.zero_le _)
    | @pair _ d b' _ _ mid _ f j g len w =>
      have atD : On rule (d ⋄ z) mid (j+m) := .left (summit w a)
      have pb := (peaks no free).1 (by omega) g atD (by rw [List.length_cons,len])
      have top := ih _ (by omega) (by omega) pb atD (kiteR h)
      have bot := ih _ (by omega) (by omega) w a h
      exact .step fire (.join top bot)
    | lift f w =>
      obtain ⟨_,_,v,eq⟩ := w
      have := walkPositive v eq
      exact .lift (ih _ (by omega) (by omega) f (along v a) h) ⟨_,_,v,eq⟩

theorem softCancel (no : ¬Earn N) (free : ¬Encounter N) (le : i+j≤N)
    (u : Peak y p (z::w::e) s i) (v : Peak x y s r j) (a : On rule x r m)
    (h : Kite w) : ∃ l, s=w::l ∧ SoftFold (y ⋄ w) (p ⋄ z ⋄ w) e l i := by
  induction i using Nat.strongRecOn generalizing p y z e s j with
  | ind i ih =>
    cases u with
    | step d f =>
      obtain ⟨_,eq,g⟩ := ih _ (by omega) (by omega) f v
      exact ⟨_,eq,.step (.left (.left d)) g⟩
    | k => exact ⟨_,rfl,.step (.left .k) .here⟩
    | u f len =>
      have act : On rule (y ⋄ w) _ _ := .left (summit v a)
      have b := (peaks no free).1 (by omega) f act (by rw [List.length_cons,len])
      exact ⟨_,rfl,.step fire (softPress no free (by omega) b act (kiteR h))⟩
    | pair g len c =>
      have z' := (peaks no free).2 (by omega) c v a
      have b' := (peaks no free).1 (by omega) g (summit z' a)
        (by rw [List.length_cons,len])
      obtain ⟨_,rfl,top⟩ := ih _ (by omega) (by omega) b' z'
      obtain ⟨_,eq,bot⟩ := ih _ (by omega) (by omega) c v
      exact ⟨_,eq,.step (.left fire) (.join top bot)⟩
    | lift g f =>
      have := peakCost g
      exact (free ⟨_,_,_,_,_,_,_,_,by omega,f,v,a⟩).elim

theorem softLocked (no : ¬Earn N) (free : ¬Encounter N) (le : i≤N)
    (g : Pays p) (u : Pass rule p x (w::e) s i) (a : On rule x s m)
    (len : e.length=s.length) (h : Kite w) (src : Feed (p ⋄ x ⋄ w) e n) :
    Feed2 x s (n+i) := by
  induction i using Nat.strongRecOn generalizing p e n with
  | ind i ih =>
    cases casesPass u with
    | step d f =>
      have v := feedSoft src (.step (.left (.left d)) (softRefl _))
      exact feedGrow2 (ih _ (by omega) (by omega) (paysStep g d) f len v) (by omega)
    | k => exact (paysK g).elim
    | u => exact (paysU g).elim
    | one => apply False.elim;simp only [List.length_cons] at len;omega
    | inner f y =>
      have high := (upper no (by omega) f (.right y a)).1
      simp only [List.length_cons] at high
      have l := (upper no (by omega) y a).1
      have top := (peaks no free).1 (by omega) f (.right y a)
        (by simp only [List.length_cons];omega)
      have bot := (peaks no free).1 (by omega) y a (by omega)
      have v := paysFirst no free (by omega) g f (by simp only [List.length_cons];omega) bot a
      obtain ⟨_,rfl,cut⟩ := softCancel no free (by omega) top bot a h
      rw [List.length_cons] at l high
      exact feedGrow2 (ih _ (by omega) (by omega) v y (by omega)
        (deliver (.step (.left fire) cut) src)) (by omega)
    | endBlock f y =>
      have high := (upper no (by omega) f (along y a)).1
      rw [List.length_cons] at high
      have low := walkUpper no (by omega) y a
      have cert := (peaks no free).1 (by omega) f (along y a)
        (by rw [List.length_cons];omega)
      have top := softPress no free (by omega) cert (along y a) h
      exact feedGrow2 (feedLift (deliver (.step (.left fire) top) src)
        ⟨_,_,y,by omega⟩) (by omega)

end FrontierResearch.SingleLinked1215

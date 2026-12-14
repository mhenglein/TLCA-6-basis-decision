import FrontierResearch.SingleFourthCases

/-! Four copies of the last variable reduce to a single remaining proposition. -/
namespace FrontierResearch.SingleFourth
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleShape SingleDecision SingleFourthCases
open SingleThree (tight)
open LastBlock (basis last feed)
open SingleRetract (row)

theorem suffix {i : Bool} {ps qs rs : List Block} {r : Block}
    (count : copies (nest i ps (qs ++ [dot]) (r :: rs)) = 4)
    (yes : Complete (basis (nest i ps (qs ++ [dot]) (r :: rs)))) :
    Extra (nest i ps (qs ++ [dot]) (r :: rs)) := by
  let a := letter i
  let b := letter (!i)
  let l := feed a ps
  let g := feed b (qs ++ [dot])
  let top := Body.fork l g
  have s : copies a + ps.length ≤ copies l := count_feed a ps
  have t : copies b + (qs.length+1) ≤ copies g := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using count_feed b (qs ++ [dot])
  have u : copies top + (rs.length+1) ≤ 4 := by
    rw [← count]
    exact count_feed top (r :: rs)
  change copies l + copies g + (rs.length+1) ≤ 4 at u
  by_cases extra : 1 < ps.length + qs.length + rs.length
  · have ep := tight ps (a := a) (by change copies l ≤ _; omega)
    have eq := tight (qs ++ [dot]) (a := b) (by
      change copies g ≤ _
      rw [List.length_append,List.length_singleton]
      omega)
    have er := tight (r :: rs) (a := top) (by
      change copies (nest i ps (qs ++ [dot]) (r :: rs)) ≤ copies l + copies g + (rs.length+1)
      omega)
    rw [List.length_append,List.length_singleton] at eq
    rw [ep,eq,er] at yes
    exact (trailing i ps.length qs.length rs.length yes).elim
  cases ps with
  | cons p ps =>
    rw [List.length_cons] at extra
    have f := List.length_eq_zero_iff.mp (show ps.length = 0 by omega)
    have g := List.length_eq_zero_iff.mp (show qs.length = 0 by omega)
    have h := List.length_eq_zero_iff.mp (show rs.length = 0 by omega)
    subst ps qs rs
    exact pCase count yes
  | nil =>
    cases i with
    | false => exact (SinglePrefix.unpadded _ _ yes).elim
    | true =>
      cases qs with
      | cons q qs =>
        rw [List.length_cons] at extra
        have f := List.length_eq_zero_iff.mp (show qs.length = 0 by omega)
        have g := List.length_eq_zero_iff.mp (show rs.length = 0 by omega)
        subst qs rs
        exact qCase count yes
      | nil =>
        cases rs with
        | nil => exact endCase count yes
        | cons b rs =>
          rw [List.length_cons] at extra
          have f := List.length_eq_zero_iff.mp (show rs.length = 0 by omega)
          subst rs
          exact (rCase count yes).elim

/-- The only undetermined case with four copies of the third argument
is the right-associated final triple. -/
theorem reduce (o : once c) (count : copies c = 4) :
    Complete (basis c) ↔
      (∃ i ps qs r, c = row i ps qs r) ∨
      Extra c := by
  constructor
  · intro h
    obtain ⟨i,ps,qs,rs,rfl,out⟩ := SingleBoundary.necessary o h
    cases rs with
    | nil =>
      obtain ⟨ws,p,e⟩ := (List.eq_nil_or_concat ps).resolve_left
        (out.resolve_right (fun n => n rfl))
      rw [List.concat_eq_append] at e
      exact .inl ⟨i,ws,qs,p,by rw [e]; rfl⟩
    | cons r rs =>
      exact .inr (suffix count h)
  · rintro (⟨i,ps,qs,r,rfl⟩ | h)
    · exact SingleRetract.complete i ps qs r
    · exact enough h

end FrontierResearch.SingleFourth

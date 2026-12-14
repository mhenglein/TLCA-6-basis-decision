import FrontierResearch.SingleBoundary
import FrontierResearch.SinglePrefix

/-! Reduce all three-copy instances to one literal body. The theorem
keeps its completeness as a proposition on the right. -/
namespace FrontierResearch.SingleThree
open SingleShape SingleDecision
open TriadRows (Row kr gr hole)
open LastBlock (basis last feed)
open SingleRetract (row)

def remaining : Row := .fork (.fork gr (.fork kr hole)) (.fork hole hole)

theorem tight (ps : List Block) (h : copies (feed a ps) ≤ copies a + ps.length) :
    ps = dots ps.length := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    have b := count_feed (.fork a (last p)) ps
    have k := positive_count p
    rw [copies] at b
    rw [feed,List.length_cons] at h
    have e : copies (last p) ≤ 1 := by omega
    have t := ih (a := .fork a (last p)) (by rw [copies]; omega)
    simp only [dots,List.length_cons,List.replicate_succ,small_block e]
    exact congrArg (List.cons dot) t

theorem pair (h : copies (last p) = 2) : p = .fork dot dot := by
  cases p with
  | leaf => change 1 = 2 at h; cases h
  | fork p q =>
    rw [last,copies] at h
    have a := positive_count p
    have b := positive_count q
    rw [small_block (p := p) (by omega),small_block (p := q) (by omega)]

theorem suffix {i : Bool} {ps qs rs : List Block} {r : Block}
    (count : copies (nest i ps (qs ++ [dot]) (r :: rs)) = 3)
    (yes : Complete (basis (nest i ps (qs ++ [dot]) (r :: rs)))) :
    nest i ps (qs ++ [dot]) (r :: rs) = remaining := by
  let a := letter i
  let b := letter (!i)
  let l := feed a ps
  let g := feed b (qs ++ [dot])
  let top := Body.fork l g
  have s : copies a + ps.length ≤ copies l := count_feed a ps
  have t : copies b + (qs.length+1) ≤ copies g := by
    simpa only [List.length_append,List.length_cons,List.length_nil] using count_feed b (qs ++ [dot])
  have u : copies top + (rs.length+1) ≤ 3 := by
    rw [← count]
    exact count_feed top (r :: rs)
  change copies l + copies g + (rs.length+1) ≤ 3 at u
  by_cases extra : 0 < ps.length + qs.length + rs.length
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
  have hp : ps = [] := List.length_eq_zero_iff.mp (by omega)
  have hq : qs = [] := List.length_eq_zero_iff.mp (by omega)
  have hr : rs = [] := List.length_eq_zero_iff.mp (by omega)
  subst ps qs rs
  cases i with
  | false => exact (SinglePrefix.unpadded _ _ yes).elim
  | true =>
    change 0 + (0 + 1) + copies (last r) = 3 at count
    rw [pair (p := r) (by omega)]
    rfl

/-- All three-copy bodies. The six definite positives are the two
orders of three outer-final constructions. -/
theorem reduce (o : once c) (count : copies c = 3) :
    Complete (basis c) ↔
      (∃ i ps qs r, c = row i ps qs r) ∨
      (c = remaining ∧ Complete (basis remaining)) := by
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
      have e := suffix count h
      rw [e] at h
      exact .inr ⟨e,h⟩
  · rintro (⟨i,ps,qs,r,rfl⟩ | ⟨rfl,h⟩)
    · exact SingleRetract.complete i ps qs r
    · exact h

end FrontierResearch.SingleThree

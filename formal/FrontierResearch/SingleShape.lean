import FrontierResearch.SingleStack

/-! Parse by the left-to-right word of older leaves. Arbitrary one-letter
trees can occur as arguments. No typing or simplicity assumption. -/
namespace FrontierResearch.SingleShape
open TriadRows (Row hole kr gr)
open LastBlock (basis last feed)
open SingleStack

abbrev Block := Body 1
abbrev dot : Block := .leaf none

def letter (bit : Bool) : Row := if bit then gr else kr

def word : Row → List Bool
  | .leaf none => []
  | .leaf (some none) => [true]
  | .leaf (some (some none)) => [false]
  | .fork s t => word s ++ word t

/-- The other two names occur exactly once each, in either order. -/
def once (c : Row) : Prop := ∃ bit, word c = [bit,!bit]

def nest (bit : Bool) (ps qs rs : List Block) : Row :=
  feed (.fork (feed (letter bit) ps) (feed (letter (!bit)) qs)) rs

theorem feed_append (a : Row) (ps qs : List Block) :
    feed a (ps ++ qs) = feed (feed a ps) qs := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => exact ih _

theorem empty (h : word c = []) : ∃ p, c = last p := by
  induction c with
  | leaf i =>
    match i with
    | none => exact ⟨dot,rfl⟩
    | some none | some (some none) => contradiction
  | fork p q f g =>
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp h
    obtain ⟨s,rfl⟩ := f a
    obtain ⟨t,rfl⟩ := g b
    exact ⟨.fork s t,rfl⟩

theorem block_head (p : Block) : lastHead (last p) := by
  induction p with
  | leaf => rfl
  | fork _ _ h _ => exact h

theorem block_pure (p : Block) : pureX (last p) := by
  induction p with
  | leaf => rfl
  | fork _ _ h k => exact Bool.and_eq_true_iff.mpr ⟨h,k⟩

theorem block_guarded (p : Block) : guarded (last p) := by
  cases p with
  | leaf => rfl
  | fork s t => exact Bool.or_eq_true_iff.mpr (.inl (block_pure (.fork s t)))

theorem hide_feed (ps : List Block) (h : hidden c) : hidden (feed c ps) := by
  induction ps generalizing c with
  | nil => exact h
  | cons p ps ih =>
    exact ih (c := .fork c (last p))
      (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨h,block_head p⟩)))

theorem shallow_feed (ps : List Block) (h : shallow c) : shallow (feed c ps) := by
  induction ps generalizing c with
  | nil => exact h
  | cons p ps ih =>
    exact ih (c := .fork c (last p)) (Bool.and_eq_true_iff.mpr ⟨h,block_guarded p⟩)

theorem one (h : word c = [i]) :
    lastHead c ∨ ∃ ps, c = feed (letter i) ps := by
  induction c with
  | leaf v =>
    match v with
    | none => exact .inl rfl
    | some none | some (some none) =>
      simp only [word,List.cons.injEq] at h
      cases h.1
      exact .inr ⟨[],rfl⟩
  | fork s t f _ =>
    rcases List.append_eq_singleton_iff.mp h with ⟨a,_⟩ | ⟨a,b⟩
    · obtain ⟨p,rfl⟩ := empty a
      exact .inl (block_head p)
    obtain ⟨p,rfl⟩ := empty b
    rcases f a with z | ⟨ps,rfl⟩
    · exact .inl z
    · exact .inr ⟨ps ++ [p],by rw [feed_append]; rfl⟩

theorem two (h : word c = [i,!i]) :
    hidden c ∨ ∃ ps qs rs, c = nest i ps qs rs := by
  induction c with
  | leaf v => exact .inl rfl
  | fork s t f _ =>
    rcases List.append_eq_cons_iff.mp h with ⟨a,_⟩ | ⟨l,a,b⟩
    · obtain ⟨p,rfl⟩ := empty a
      exact .inl (Bool.or_eq_true_iff.mpr (.inl (block_head p)))
    rcases List.append_eq_singleton_iff.mp b.symm with ⟨rfl,z⟩ | ⟨rfl,z⟩
    · rcases one a with v | ⟨ps,rfl⟩
      · exact .inl (Bool.or_eq_true_iff.mpr (.inl v))
      rcases one z with v | ⟨qs,rfl⟩
      · have d : hidden (letter i) := by cases i <;> rfl
        exact .inl (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
          ⟨hide_feed ps d,v⟩)))
      exact .inr ⟨ps,qs,[],rfl⟩
    · obtain ⟨p,rfl⟩ := empty z
      rcases f a with v | ⟨ps,qs,rs,rfl⟩
      · exact .inl (hide_feed [p] v)
      exact .inr ⟨ps,qs,rs ++ [p],by unfold nest; rw [feed_append]; rfl⟩

theorem guarded_feed (h : guarded c) (no : dot ∉ qs) : guarded (feed c qs) := by
  induction qs generalizing c with
  | nil => exact h
  | cons q qs ih =>
    simp only [List.mem_cons,not_or] at no
    cases q with
    | leaf i =>
      match i with
      | none => exact (no.1 rfl).elim
    | fork p q =>
      apply ih (c := .fork c (last (.fork p q))) _ no.2
      exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
        ⟨h,block_pure (.fork p q)⟩))

theorem has_dot (qs : List Block) : dot ∈ qs ∨ dot ∉ qs := by
  induction qs with
  | nil => exact .inr (fun h => nomatch h)
  | cons q qs ih =>
    cases q with
    | leaf i => match i with
      | none => exact .inl (.head _)
    | fork p q =>
      rcases ih with h | h
      · exact .inl (.tail _ h)
      · exact .inr (fun e => h ((List.mem_cons.mp e).resolve_left (fun x => nomatch x)))

theorem needs_inner (h : Complete (basis (nest i ps qs rs))) : dot ∈ qs := by
  rcases has_dot qs with v | no
  · exact v
  exfalso
  have a : shallow (letter i) := by cases i <;> rfl
  have b : guarded (letter (!i)) := by cases i <;> rfl
  exact shallow_fails (shallow_feed rs (c := .fork _ _) (Bool.and_eq_true_iff.mpr
    ⟨shallow_feed ps a,guarded_feed b no⟩)) h

theorem needs_outer (h : Complete (basis (nest i ps qs rs))) : ps ≠ [] ∨ rs ≠ [] := by
  cases ps with
  | cons => exact .inl (by intro e; cases e)
  | nil =>
    cases rs with
    | cons => exact .inr (by intro e; cases e)
    | nil => exact (last_fails (c := nest i [] qs []) (by cases i <;> rfl) h).elim

/-- C037, strengthened by the one-child test from C040. -/
theorem position (o : once c) (h : Complete (basis c)) :
    ∃ i ps qs rs, c = nest i ps qs rs ∧ dot ∈ qs ∧ (ps ≠ [] ∨ rs ≠ []) := by
  obtain ⟨i,a⟩ := o
  rcases two a with x | ⟨ps,qs,rs,rfl⟩
  · exact (hidden_fails x h).elim
  · exact ⟨i,ps,qs,rs,rfl,needs_inner h,needs_outer h⟩

end FrontierResearch.SingleShape

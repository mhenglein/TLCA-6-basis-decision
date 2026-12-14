import FrontierResearch.SingleShape

/-! A protected final operand on the inner spine rules out composition.
There is no assumption on the number, size or location of the other
one-letter trees. The argument uses only head paths. -/
namespace FrontierResearch.SingleSuffix
open SingleTrace SingleShape
open TriadRows (Row)
open LastBlock (basis feed last)

variable {c : Row}

theorem left (s : Path c p q) (a : Raw) : Path c (p ⋄ a) (q ⋄ a) := by
  induction s with
  | done => exact .done
  | more m _ ih => exact .more (.left m) ih

theorem unique (m : Step c p q) (n : Step c p r) : q = r := by
  induction m generalizing r with
  | k =>
    cases n with
    | k => rfl
    | left h => cases h with
      | left a => cases a
  | u =>
    cases n with
    | u => rfl
    | left h => cases h with
      | left a => cases a with
        | left b => cases b
  | left h ih =>
    cases n with
    | left a => rw [ih a]
    | k => cases h with
      | left a => cases a
    | u => cases h with
      | left a => cases a with
        | left b => cases b

/-- Dead terms head-reduce to an applied x. -/
def Dead (c : Row) (p : Raw) :=
  ∃ v q, Path c p (v ⋄ q) ∧ SingleStack.startsX v

theorem dead_ap (a : Dead c p) (q : Raw) : Dead c (p ⋄ q) := by
  obtain ⟨v,w,h,s⟩ := a
  exact ⟨_,_,left h q,s⟩

theorem dead_step (s : Step c p q) (a : Dead c p) : Dead c q := by
  obtain ⟨v,w,h,t⟩ := a
  cases h with
  | done => exact (SingleStack.stuck s t).elim
  | more m r =>
    cases unique s m
    exact ⟨v,w,r,t⟩

theorem not_dead (h : ¬ SingleStack.startsX p) (s : ∀ {q}, Step c p q → False) :
    ¬ Dead c p := by
  rintro ⟨v,w,path,t⟩
  cases path with
  | done => exact h t
  | more m _ => exact s m

/- Loose terms have a head with admissible arguments. An admissible
application has a guarded final operand, unless already dead. Guarded
terms are also admissible, and cannot expose bare x. -/
mutual
  inductive Loose (c : Row) : Raw → Prop
    | start {p} : Admits c p → Loose c p
    | push {p q} : Loose c p → Admits c q → Loose c (p ⋄ q)

  inductive Admits (c : Row) : Raw → Prop
    | name {i} : Admits c (.name i)
    | k : Admits c .k
    | u : Admits c .u
    | dead {p} : Dead c p → Admits c p
    | endIn {p q} : Loose c p → Guard c q → Admits c (p ⋄ q)

  inductive Guard (c : Row) : Raw → Prop
    | safe {p} : Admits c p → (Path c p X → False) → Guard c p
    | push {p q} : Admits c p → Guard c q → Guard c (p ⋄ q)
end

theorem admits (h : Guard c p) : Admits c p := by
  cases h with
  | safe a _ => exact a
  | push a b => exact .endIn (.start a) b

theorem dead_guard (h : Dead c p) : Guard c p := by
  refine .safe (.dead h) (fun s => ?_)
  obtain ⟨v,w,t,_⟩ := preserve dead_step s h
  cases t with
  | more m _ => cases m

theorem see (h : Admits c (p ⋄ q)) :
    Dead c (p ⋄ q) ∨ (Loose c p ∧ Guard c q) := by
  cases h with
  | dead a => exact .inl a
  | endIn a b => exact .inr ⟨a,b⟩

theorem split (h : Loose c (p ⋄ q)) :
    Dead c (p ⋄ q) ∨ (Loose c p ∧ Admits c q) := by
  cases h with
  | push a b => exact .inr ⟨a,b⟩
  | start a => exact (see a).imp_right fun v => ⟨v.1,admits v.2⟩

/-- If the last input is admissible, every new operand is admissible.
If it is guarded, all the new operands are guarded. The double negation
keeps the construction independent of decidability of normalization. -/
structure RuleOK (c : Row) : Prop where
  loose : ∀ {a b z}, Admits c a → Admits c b → Admits c z → ¬¬ Loose c (run a b z c)
  guard : ∀ {a b z}, Admits c a → Admits c b → Guard c z → Guard c (run a b z c)

theorem loose_step (ok : RuleOK c) (s : Step c p q) (h : Loose c p) : ¬¬ Loose c q := by
  intro no
  induction s with
  | @left p q a m ih =>
    rcases split h with d | ⟨v,w⟩
    · exact no (.start (.dead (dead_step (.left m) d)))
    · exact ih v (fun b => no (.push b w))
  | k =>
    rcases split h with d | ⟨v,_⟩
    · exact no (.start (.dead (dead_step .k d)))
    rcases split v with d | ⟨_,w⟩
    · exact no (.start (.dead (dead_step .k (dead_ap d X))))
    exact no (.start w)
  | u =>
    rcases split h with d | ⟨v,z⟩
    · exact no (.start (.dead (dead_step .u d)))
    rcases split v with d | ⟨w,b⟩
    · exact no (.start (.dead (dead_step .u (dead_ap d _))))
    rcases split w with d | ⟨_,a⟩
    · exact no (.start (.dead (dead_step .u (dead_ap (dead_ap d _) _))))
    exact ok.loose a b z no

theorem admit_step (ok : RuleOK c) (s : Step c p q) (h : Admits c p) : ¬¬ Admits c q := by
  intro no
  cases s with
  | left m =>
    rcases see h with d | ⟨v,w⟩
    · exact no (.dead (dead_step (.left m) d))
    exact loose_step ok m v (fun a => no (.endIn a w))
  | k =>
    rcases see h with d | ⟨v,_⟩
    · exact no (.dead (dead_step .k d))
    rcases split v with d | ⟨_,w⟩
    · exact no (.dead (dead_step .k (dead_ap d X)))
    exact no w
  | u =>
    rcases see h with d | ⟨v,z⟩
    · exact no (.dead (dead_step .u d))
    rcases split v with d | ⟨w,b⟩
    · exact no (.dead (dead_step .u (dead_ap d _)))
    rcases split w with d | ⟨_,a⟩
    · exact no (.dead (dead_step .u (dead_ap (dead_ap d _) _)))
    exact no (admits (ok.guard a b z))

theorem guard_step (ok : RuleOK c) (s : Step c p q) (h : Guard c p) : ¬¬ Guard c q := by
  intro no
  cases h with
  | safe v n => exact admit_step ok s v (fun a => no (.safe a (fun t => n (.more s t))))
  | push v z =>
    cases s with
    | left m => exact admit_step ok m v (fun a => no (.push a z))
    | k =>
      rcases see v with d | ⟨_,a⟩
      · exact no (dead_guard (dead_step .k (dead_ap d X)))
      exact no a
    | u =>
      rcases see v with d | ⟨w,b⟩
      · exact no (dead_guard (dead_step .u (dead_ap d _)))
      rcases split w with d | ⟨_,a⟩
      · exact no (dead_guard (dead_step .u (dead_ap (dead_ap d _) _)))
      exact no (ok.guard a (admits b) z)

theorem persist {P : Raw → Prop} (step : ∀ {p q}, Step c p q → P p → ¬¬ P q)
    (s : Path c p q) (h : P p) : ¬¬ P q := by
  induction s with
  | done => exact fun n => n h
  | more m _ ih => exact fun n => step m h (fun v => ih v n)

theorem never (ok : RuleOK c) (s : Path c p X) (h : Guard c p) : False := by
  apply persist (guard_step ok) s h
  intro a
  cases a with
  | safe _ no => exact no .done

theorem old_guard (h : old p) : Guard c p := by
  induction p with
  | name i =>
    refine .safe .name ?_
    intro t
    cases t with
    | done => exact h rfl
    | more m _ => cases m
  | k =>
    exact .safe .k (fun t => by cases t with | more m _ => cases m)
  | u =>
    exact .safe .u (fun t => by cases t with | more m _ => cases m)
  | ap _ _ f g => exact .push (admits (f h.1)) (g h.2)

theorem fails (ok : RuleOK c) : ¬ Complete (basis c) := by
  intro complete
  obtain ⟨p,q,r,h,s,t,v⟩ := twice complete
  have start : Loose c (p ⋄ X) := .push (.start (admits (old_guard h))) .name
  apply persist (loose_step ok) s start
  intro a
  have clean (t : Raw) : ¬ Dead c (F ⋄ t) :=
    not_dead (by intro b; cases b) (by intro _ m; cases m with | left l => cases l)
  have b := (split a).resolve_left (clean q)
  apply persist (admit_step ok) t b.2
  intro d
  exact never ok v ((see d).resolve_left (clean r)).2

theorem strong_block (p : Block) (h : Guard c z) : Guard c (run a b z (last p)) := by
  induction p with
  | leaf => exact h
  | fork _ _ f g => exact .push (admits f) g

theorem applied_block (p : Block) (h : Path c z X) (q : Raw) :
    Dead c (run a b z (last p) ⋄ q) := by
  induction p generalizing q with
  | leaf => exact ⟨X,q,left h q,rfl⟩
  | fork s t f _ => exact dead_ap (f (run a b z (last t))) q

theorem weak_block (p q : Block) (h : Admits c z) :
    ¬¬ Guard c (run a b z (last (.fork p q))) := by
  intro no
  have n : ¬ Path c z X := fun t => no (dead_guard (applied_block p t _))
  exact no (strong_block _ (.safe h n))

theorem strong_feed (ps : List Block) (ha : Admits c (run a b z d)) (hz : Guard c z) :
    Admits c (run a b z (feed d ps)) := by
  induction ps generalizing d with
  | nil => exact ha
  | cons p ps ih =>
    exact ih (d := .fork d (last p)) (admits (.push ha (strong_block p hz)))

theorem loose_feed (ps : List Block) (ha : Loose c (run a b z d)) (hz : Admits c z) :
    ¬¬ Loose c (run a b z (feed d ps)) := by
  induction ps generalizing d with
  | nil => exact fun no => no ha
  | cons p ps ih =>
    intro no
    have k (g : Admits c (run a b z (last p))) :=
      ih (d := .fork d (last p)) (.push ha g) no
    cases p with
    | leaf => exact k hz
    | fork s t => exact weak_block s t hz (fun h => k (admits h))

theorem strong_extension (rs : List Block)
    (ha : Guard c (run a b z d)) (hz : Guard c z) :
    Guard c (run a b z (feed d rs)) := by
  induction rs generalizing d with
  | nil => exact ha
  | cons p ps ih =>
    exact ih (d := .fork d (last p)) (.push (admits ha) (strong_block p hz))

theorem at_letter (i : Bool) (ha : Admits c a) (hb : Admits c b) :
    Admits c (run a b z (letter i)) := by cases i <;> assumption

/-- The inner list may contain bare x earlier. A non-leaf *last*
argument still suffices to prevent the required observation. -/
theorem blocked (i : Bool) (ps qs rs : List Block) (p q : Block) :
    ¬ Complete (basis (nest i ps (qs ++ [.fork p q]) rs)) := by
  apply fails
  constructor
  · intro a b z ha hb hz no
    -- Retain the rule index while rewriting only the instantiated body.
    unfold nest at no
    conv at no => arg 1; arg 2; arg 4; rw [feed_append]
    apply loose_feed ps (.start (at_letter (z := z) i ha hb)) hz
    intro l
    apply loose_feed qs (.start (at_letter (z := z) (!i) ha hb)) hz
    intro r
    apply weak_block (a := a) (b := b) p q hz
    intro endG
    exact loose_feed rs (d := .fork (feed (letter i) ps) (feed (feed (letter (!i)) qs) [.fork p q])) (.push l (.endIn r endG)) hz no
  · intro a b z ha hb hz
    unfold nest
    conv => arg 2; arg 4; rw [feed_append]
    apply strong_extension rs _ hz
    exact .push (strong_feed ps (at_letter i ha hb) hz)
      (.push (strong_feed qs (at_letter (!i) ha hb) hz) (strong_block _ hz))

end FrontierResearch.SingleSuffix

import FrontierResearch.SingleHead

/-! A uniform exchange obstruction. The first binder heads the rule.
Immediately under it come second-headed trees on the other two binders,
then any list of trees on the final binder. No counts are bounded. -/
namespace FrontierResearch.SinglePrefix
open SingleTrace SingleHead SingleShape
open TriadRows (Row kr gr hole)
open LastBlock (basis feed last)

inductive Plain (c : Row) : Raw → Prop
  | k : Plain c .k
  | u : Plain c .u
  | known {p} : Later c p → Plain c p
  | ap {p q} : Plain c p → Plain c q → Plain c (p ⋄ q)

inductive Live (c : Row) : Raw → Prop
  | x : Live c X
  | quiet {p} : Plain c p → ¬ Later c p → Live c p
  | ap {p q} : Live c p → Live c q → Live c (p ⋄ q)

theorem old_plain (h : old p) : Plain c p := by
  induction p with
  | name i =>
    match i with
    | none => exact (h rfl).elim
    | some none => exact .known ⟨0,_,.done,rfl⟩
  | k => exact .k
  | u => exact .u
  | ap _ _ a b => exact .ap (a h.1) (b h.2)

theorem plain_run (d : Row) (ha : Plain c a) (hb : Plain c b) (hz : Plain c z) :
    Plain c (run a b z d) := by
  induction d with
  | leaf i =>
    match i with
    | none => exact hz
    | some none => exact hb
    | some (some none) => exact ha
  | fork _ _ f g => exact .ap f g

theorem parts (h : Plain c (p ⋄ q)) (s : ¬ Later c (p ⋄ q)) :
    Plain c p ∧ Plain c q ∧ ¬ Later c p := by
  cases h with
  | known e => exact (s e).elim
  | ap a b => exact ⟨a,b,fun v => s (later_ap v _)⟩

theorem plain_step (m : Step c p q) (h : Plain c p) (n : ¬ Later c p) : Plain c q := by
  induction m with
  | left _ ih =>
    obtain ⟨a,b,e⟩ := parts h n
    exact .ap (ih a e) b
  | k =>
    obtain ⟨a,_,e⟩ := parts h n
    exact (parts a e).2.1
  | u =>
    obtain ⟨ab,z,t⟩ := parts h n
    obtain ⟨a,b,e⟩ := parts ab t
    exact plain_run c (parts a e).2.1 b z

theorem k_live (h : Live c (.k ⋄ p)) : Live c p := by
  cases h with
  | ap _ a => exact a
  | quiet a n =>
    exact .quiet (parts a n).2.1 (fun v => n (earlier ((later_step .k).mpr v)))

def RuleOK (c : Row) := ∀ {a b z}, Live c (.u ⋄ a ⋄ b) → Live c z → ¬¬ Live c (run a b z c)

theorem live_step (ok : RuleOK c) (m : Step c p q) (h : Live c p) : ¬¬ Live c q := by
  intro no
  induction m with
  | left v ih =>
    cases h with
    | quiet a b =>
      exact no (.quiet (plain_step (.left v) a b) (fun w => b ((later_step (.left v)).mpr w)))
    | ap f g => exact ih f (fun w => no (.ap w g))
  | k =>
    cases h with
    | quiet a b => exact no (.quiet (plain_step .k a b) (fun w => b ((later_step .k).mpr w)))
    | ap f _ => exact no (k_live f)
  | u =>
    cases h with
    | quiet p n => exact no (.quiet (plain_step .u p n) (fun w => n ((later_step .u).mpr w)))
    | ap f g => exact ok f g no

theorem fails (ok : RuleOK c) : ¬ Complete (basis c) := by
  intro complete
  obtain ⟨p,q,h,s,t⟩ := exchange complete
  have n : ¬ Later c p := fun a =>
    no_later (p := X ⋄ q) rfl (preserve (fun m => (later_step m).mp) s (later_ap a X))
  apply SingleSuffix.persist (live_step ok) s (.ap (.quiet (old_plain h) n) .x)
  intro v
  cases v with
  | quiet a b =>
    cases (parts a b).1 with
    | known w => exact no_later (p := X) rfl w
  | ap _ g =>
    apply SingleSuffix.persist (live_step ok) t g
    intro w
    cases w with
    | quiet _ no => exact no ⟨0,_,.done,rfl⟩

inductive Other : Row → Prop
  | b : Other gr
  | x : Other hole
  | ap {p q} : Other p → Other q → Other (.fork p q)

inductive Second : Row → Prop
  | b : Second gr
  | ap {p q} : Second p → Other q → Second (.fork p q)

inductive Prefix : Row → Prop
  | first : Prefix kr
  | ap {p q} : Prefix p → Second q → Prefix (.fork p q)

theorem second_later (h : Second d) (v : Later c b) : Later c (run a b z d) := by
  induction h with
  | b => exact v
  | ap _ _ f => exact later_ap f _

theorem other_live (h : Other d) (v : Live c b) (w : Live c z) :
    Live c (run a b z d) := by
  induction h with
  | b => exact v
  | x => exact w
  | ap _ _ f g => exact .ap f g

theorem second_live (h : Second d) (v : Live c b) (w : Live c z) :
    Live c (run a b z d) := by
  induction h with
  | b => exact v
  | ap _ t f => exact .ap f (other_live t v w)

theorem known_prefix (h : Prefix d) (v : Plain c a) (w : Later c b) :
    Plain c (run a b z d) := by
  induction h with
  | first => exact v
  | ap _ t f => exact .ap f (.known (second_later t w))

theorem varying (h : Prefix d) (w : Later c b) :
    Change (Later c) (run a b z d) (run a b X d) := by
  induction h with
  | first => exact .same
  | ap _ t f => exact .ap f (.win (second_later t w))

theorem live_prefix (h : Prefix d) (v : Live c a) (w : Live c b) (wz : Live c z) :
    Live c (run a b z d) := by
  induction h with
  | first => exact v
  | ap _ t f => exact .ap f (second_live t w wz)

theorem live_block (p : Block) (h : Live c z) : Live c (run a b z (last p)) := by
  induction p with
  | leaf => exact h
  | fork _ _ f g => exact .ap f g

theorem live_feed (ps : List Block) (h : Live c (run a b z d)) (hz : Live c z) :
    Live c (run a b z (feed d ps)) := by
  induction ps generalizing d with
  | nil => exact h
  | cons p ps ih => exact ih (d := .fork d (last p)) (.ap h (live_block p hz))

theorem extend (ps : List Block) (h : Later c (run a b z d)) :
    Later c (run a b z (feed d ps)) := by
  induction ps generalizing d with
  | nil => exact h
  | cons p ps ih => exact ih (d := .fork d (last p)) (later_ap h _)

theorem from_first (h : Prefix d) (v : Later c a) : Later c (run a b z d) := by
  induction h with
  | first => exact v
  | ap _ _ f => exact later_ap f _

theorem ready (h : Prefix d) (rs : List Block) (v : Live (feed d rs) (.u ⋄ a)) :
    Live (feed d rs) a := by
  cases v with
  | ap _ a => exact a
  | quiet p n =>
    apply Live.quiet (parts p n).2.1
    intro e
    exact n (earlier (earlier ((later_step .u).mpr (extend rs (from_first h e)))))

theorem checked (h : Prefix d) (rs : List Block) : RuleOK (feed d rs) := by
  intro a b z ab hz no
  cases ab with
  | ap v w => exact no (live_feed rs (live_prefix h (ready h rs v) w hz) hz)
  | quiet p n =>
    obtain ⟨pa,pb,na⟩ := parts p n
    have va := ready h rs (.quiet pa na)
    apply no (live_feed rs (live_prefix h va (.quiet pb ?_) hz) hz)
    intro e
    have firstPlain := (parts pa na).2.1
    apply no (live_feed rs (.quiet (known_prefix h firstPlain e) ?_) hz)
    intro q
    have v := replace q (varying h e)
    exact n (earlier ((later_step .u).mpr (extend rs v)))

theorem blocked (h : Prefix d) (rs : List Block) : ¬ Complete (basis (feed d rs)) :=
  fails (checked h rs)

theorem second_feed (qs : List Block) : Second (feed gr qs) := by
  suffices ∀ t, Second t → Second (feed t qs) from this _ .b
  induction qs with
  | nil => exact fun _ h => h
  | cons p ps ih =>
    have v : Other (last p) := by
      induction p with
      | leaf => exact .x
      | fork _ _ l r => exact .ap l r
    exact fun t h => ih _ (.ap h v)

/-- An independent, more general proof of the first-argument exclusion. -/
theorem unpadded (qs rs : List Block) : ¬ Complete (basis (nest false [] qs rs)) :=
  blocked (.ap .first (second_feed qs)) rs

end FrontierResearch.SinglePrefix

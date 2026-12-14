import FrontierResearch.SingleSuffix

/-! An exchange obstruction. E j ignores j inputs and returns f. A plain
term can have such an eraser hidden in it. Live terms are the ones that
may appear in the suffix starting at the fresh x. -/
namespace FrontierResearch.SingleLive
open SingleTrace SingleShape
open TriadRows (Row)
open LastBlock (basis feed last delay)

variable {c : Row}

def E (c : Row) (p : Raw) (j : Nat) := Conv (interp c p) (delay (interp c F) j)
def Silent (c : Row) (p : Raw) := ∀ j, E c p j → False

inductive Plain (c : Row) : Raw → Prop
  | k : Plain c .k
  | u : Plain c .u
  | eraser {p j} : E c p j → Plain c p
  | ap {p q} : Plain c p → Plain c q → Plain c (p ⋄ q)

inductive Live (c : Row) : Raw → Prop
  | x : Live c X
  | quiet {p} : Plain c p → Silent c p → Live c p
  | over {p q} : E c p 0 → Live c (p ⋄ q)
  | ap {p q} : Live c p → Live c q → Live c (p ⋄ q)

theorem equation (s : Step c p q) : Conv (interp c p) (interp c q) := by
  obtain ⟨_,t⟩ := simulate s
  exact Cancel.steps_conv t.path.steps

theorem spill (e : E c p (j+1)) (q : Raw) : E c (p ⋄ q) j :=
  (Conv.ap e (.refl (interp c q))).trans (k_two _ _)

theorem no_zero (h : Partial p) : ¬ E c p 0 := by
  intro e
  obtain ⟨_,v⟩ := partial_lam h c
  have path := Head.expose_name (v.symm.trans (show Conv (interp c p) (interp c F) from e))
  cases path with
  | more m _ => cases m

theorem extend (h : Partial p) (e : E c p j) (q : Raw) : ∃ k, E c (p ⋄ q) k := by
  cases j with
  | zero => exact (no_zero h e).elim
  | succ => exact ⟨_,spill e q⟩

theorem old_plain (h : old p) : Plain c p := by
  induction p with
  | name i =>
    match i with
    | none => exact (h rfl).elim
    | some none => exact .eraser (j := 0) (.refl _)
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

theorem plain_step (s : Step c p q) (h : Plain c p) : Plain c q := by
  have move {a b j} (m : Step c a b) (u : E c a j) : Plain c b :=
    .eraser (j := j) ((equation m).symm.trans u)
  induction s with
  | left m ih =>
    cases h with
    | eraser e => exact move (.left m) e
    | ap p q => exact .ap (ih p) q
  | @k p q =>
    cases h with
    | eraser e => exact move .k e
    | ap f _ =>
      cases f with
      | eraser e =>
        obtain ⟨_,d⟩ := extend .k1 e q
        exact move .k d
      | ap _ a => exact a
  | @u a b z =>
    cases h with
    | eraser e => exact move .u e
    | ap f hz =>
      cases f with
      | eraser e =>
        obtain ⟨_,d⟩ := extend .u2 e z
        exact move .u d
      | ap g hb =>
        cases g with
        | eraser e =>
          obtain ⟨_,d⟩ := extend .u1 e b
          obtain ⟨_,w⟩ := extend .u2 d z
          exact move .u w
        | ap _ ha => exact plain_run c ha hb hz

theorem open_plain (h : Plain c (p ⋄ q)) (s : Silent c (p ⋄ q)) :
    Plain c p ∧ Plain c q := by
  cases h with
  | eraser e => exact (s _ e).elim
  | ap a b => exact ⟨a,b⟩

theorem open_live (h : Live c (p ⋄ q)) (hp : Partial p) :
    (Plain c p ∧ Plain c q ∧ Silent c (p ⋄ q)) ∨ (Live c p ∧ Live c q) := by
  cases h with
  | quiet a s =>
    have v := open_plain a s
    exact .inl ⟨v.1,v.2,s⟩
  | over e => exact (no_zero hp e).elim
  | ap a b => exact .inr ⟨a,b⟩

theorem k_live (h : Live c (.k ⋄ p)) : Live c p := by
  rcases open_live h .k with ⟨_,a,s⟩ | ⟨_,a⟩
  · exact .quiet a (fun j e => s (j+1) (.ap (.refl _) e))
  · exact a

def RuleOK (c : Row) := ∀ {a b z}, Live c (.u ⋄ a ⋄ b) → Live c z → ¬¬ Live c (run a b z c)

theorem live_step (ok : RuleOK c) (s : Step c p q) (h : Live c p) : ¬¬ Live c q := by
  intro no
  induction s with
  | left m ih =>
    cases h with
    | quiet a b =>
      exact no (.quiet (plain_step (.left m) a) (fun j e => b j ((equation (.left m)).trans e)))
    | over e => exact no (.over ((equation m).symm.trans e))
    | ap f g => exact ih f (fun w => no (.ap w g))
  | k =>
    cases h with
    | quiet a b => exact no (.quiet (plain_step .k a) (fun j e => b j ((equation .k).trans e)))
    | over e => exact (no_zero .k1 e).elim
    | ap f _ => exact no (k_live f)
  | u =>
    cases h with
    | quiet a b => exact no (.quiet (plain_step .u a) (fun j e => b j ((equation .u).trans e)))
    | over e => exact (no_zero .u2 e).elim
    | ap f g => exact ok f g no

theorem different (e : E c p j) (h : Head.Spine (n := 2) none (interp c p) m) : False := by
  cases j with
  | zero =>
    have a : Conv (interp c p) (interp c F) := e
    cases (h.bare (Head.expose_name a)).2
  | succ j =>
    have v : Conv (interp c p) (T.lam (wk (delay (interp c F) j))) :=
      Conv.trans e (k_one _)
    obtain ⟨_,r,b⟩ := Head.expose v.symm h
    cases r with
    | refl => cases b
    | more m _ => cases m

theorem not_x (e : E c p j) (s : Path c p (X ⋄ q)) : False := by
  have t : E c (X ⋄ q) j :=
    preserve (P := fun p => E c p j) (fun m v => (equation m).symm.trans v) s e
  exact different t (.push .base)

theorem not_f (ok : RuleOK c) (s : Path c p F) (h : Live c p) : False := by
  apply SingleSuffix.persist (live_step ok) s h
  intro v
  cases v with
  | quiet _ n => exact n 0 (.refl _)

theorem fails (ok : RuleOK c) : ¬ Complete (basis c) := by
  intro complete
  obtain ⟨p,q,h,s,t⟩ := exchange complete
  have ax : ¬ Plain c X := by
    intro v
    cases v with
    | eraser e => exact different e .base
  have no (v : Live c (p ⋄ X)) : False := by
    apply SingleSuffix.persist (live_step ok) s v
    intro a
    cases a with
    | quiet b _ =>
      cases b with
      | eraser e => exact not_x e .done
      | ap x _ => exact ax x
    | over e => exact different e .base
    | ap _ a => exact not_f ok t a
  apply no (.ap (.quiet (old_plain h) ?_) .x)
  intro j e
  cases j with
  | zero => exact no (.over e)
  | succ => exact not_x (spill e X) s

end FrontierResearch.SingleLive

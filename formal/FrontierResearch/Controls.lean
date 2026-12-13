import FrontierResearch.Parallel

/-! Inhabited nonbases. A selector is a rule with a one-leaf body. -/
namespace FrontierResearch.Controls
open T Parallel

def I : Rule := ⟨1, .leaf none⟩

theorem all_identity (h : Built [I] p) : Steps p I.term := by
  induction h with
  | atom h =>
    cases h with
    | head => exact .refl _
    | tail _ h => cases h
  | ap _ _ f a =>
    exact (f.app a).trans (.more
      (.beta (.refl (var none : T 1)) (.refl I.term)) (.refl _))

theorem normal_fixed {t : T n} (h : ∀ u, Step t u → u = t)
    {u} (p : Steps t u) : u = t := by
  induction p with
  | refl => rfl
  | more q _ ih =>
    cases h _ q
    exact ih h

theorem k_fixed (h : Steps K.term u) : u = K.term := by
  refine normal_fixed ?_ h
  intro t p
  cases p with
  | lam p => cases p with
    | lam p => cases p; rfl

theorem i_fixed (h : Steps I.term u) : u = I.term := by
  refine normal_fixed ?_ h
  intro t p
  cases p with
  | lam p => cases p; rfl

theorem identity_incomplete : ¬ Complete [I] := by
  intro h
  obtain ⟨p, built, eq⟩ := h K.term
  obtain ⟨d, left, right⟩ := common eq
  obtain ⟨e, i, k⟩ := confluence (all_identity built) left
  have bad := (i_fixed i).symm.trans (k_fixed (right.trans k))
  cases bad

def nonvar : T n → Prop
  | var _ => False
  | _ => True

/-- No lambda in the term has a variable as its immediate body. -/
def safe : T n → Prop
  | var _ => True
  | ap a b => safe a ∧ safe b
  | lam b => safe b ∧ nonvar b

theorem nonvar_sub (t : T n) (σ : V n → T m) (h : nonvar t) :
    nonvar (sub σ t) := by
  cases t with
  | var => exact False.elim h
  | ap | lam => trivial

theorem safe_ren (t : T n) (ρ : V n → V m) (h : safe t) : safe (ren ρ t) := by
  induction t generalizing m with
  | var => trivial
  | ap _ _ f a => exact ⟨f ρ h.1, a ρ h.2⟩
  | lam b f =>
    refine ⟨f (up ρ) h.1, ?_⟩
    have e := h.2
    cases b with
    | var => exact False.elim e
    | ap | lam => trivial

theorem safe_sub (t : T n) (σ : V n → T m) (h : safe t)
    (g : ∀ i, safe (σ i)) : safe (sub σ t) := by
  induction t generalizing m with
  | var => exact g _
  | ap _ _ f a => exact ⟨f σ h.1 g, a σ h.2 g⟩
  | lam b f =>
    refine ⟨f (liftSub σ) h.1 ?_, nonvar_sub b _ h.2⟩
    intro i
    cases i with
    | none => trivial
    | some i => exact safe_ren (σ i) (m := m+1) some (g i)

theorem safe_step {a b : T n} (p : Step a b) (h : safe a) :
    safe b ∧ (nonvar a → nonvar b) := by
  induction p with
  | name => exact ⟨h, id⟩
  | ap _ _ f g => exact ⟨⟨(f h.1).1, (g h.2).1⟩, fun _ => True.intro⟩
  | lam _ f =>
    have e := f h.1
    exact ⟨⟨e.1, e.2 h.2⟩, fun _ => True.intro⟩
  | beta _ _ f g =>
    have e := f h.1.1
    refine ⟨safe_sub _ _ e.1 ?_, fun _ => nonvar_sub _ _ (e.2 h.1.2)⟩
    intro i
    cases i with
    | none => exact (g h.2).1
    | some => trivial

theorem safe_steps {a b : T n} (p : Steps a b) (h : safe a) : safe b := by
  induction p with
  | refl => exact h
  | more q _ ih => exact ih (safe_step q h).1

def selector (r : Rule) : Prop :=
  match r.body with
  | .leaf _ => True
  | .fork _ _ => False

theorem body_safe (b : Body n) : safe b.term := by
  induction b with
  | leaf => trivial
  | fork _ _ f a => exact ⟨f,a⟩

theorem close_safe (n) (t : T n) (h : safe t) (g : nonvar t) :
    safe (close n t) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (lam t) ⟨h,g⟩ True.intro

theorem rule_safe (r : Rule) (e : ¬ selector r) : safe r.term := by
  refine close_safe _ _ (body_safe r.body) ?_
  obtain ⟨n,b⟩ := r
  cases b with
  | leaf => exact False.elim (e True.intro)
  | fork => trivial

theorem selector_required (h : Complete B) : ∃ r ∈ B, selector r := by
  obtain ⟨p, built, eq⟩ := h K.term
  obtain ⟨d, left, right⟩ := common eq
  have aux : ∀ {t}, Built B t → safe t ∨ ∃ r ∈ B, selector r := by
    intro t b
    induction b with
    | @atom r mem =>
      have dec : selector r ∨ ¬ selector r := by
        obtain ⟨n,b⟩ := r
        cases b with
        | leaf => exact .inl True.intro
        | fork => exact .inr id
      cases dec with
      | inl s => exact .inr ⟨_, mem, s⟩
      | inr s => exact .inl (rule_safe r s)
    | ap _ _ f a =>
      exact f.elim (fun u => a.elim (fun v => .inl ⟨u,v⟩) .inr) .inr
  cases aux built with
  | inr s => exact s
  | inl s =>
    have bad := safe_steps left s
    rw [k_fixed right] at bad
    exact False.elim bad.1.2

end FrontierResearch.Controls

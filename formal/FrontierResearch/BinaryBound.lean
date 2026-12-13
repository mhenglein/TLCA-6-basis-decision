import FrontierResearch
import FrontierResearch.Controls

/-! A small, tagged applicative model for the binary-arity obstruction.

The tags are intentional: a leaf tagged by a unary or binary proper rule is
not reconstructed from an interpreted lambda term.  This keeps the head
computation below deterministic.  The file is independent of the research
ledgers and is meant to provide the reusable exposure lemma for the binary
bound.
-/
namespace FrontierResearch.BinaryBound

open FrontierResearch

inductive Tag where
  | unary : Body 1 → Tag
  | binary : Body 2 → Tag

inductive Raw (α : Type) where
  | name : α → Raw α
  | rule : Tag → Raw α
  | ap : Raw α → Raw α → Raw α

def fill {n : Nat} {α : Type} (σ : V n → Raw α) : Body n → Raw α
  | .leaf i => σ i
  | .fork a b => Raw.ap (fill σ a) (fill σ b)

def oneSub {α : Type} (a : Raw α) : V 1 → Raw α
  | none => a

def twoSub {α : Type} (a b : Raw α) : V 2 → Raw α
  | none => a
  | some none => b

def headName {α : Type} (x : α) : Raw α → Prop
  | Raw.name y => x = y
  | Raw.rule _ => False
  | Raw.ap f _ => headName x f

inductive HeadStep {α : Type} : Raw α → Raw α → Prop where
  | unary {b : Body 1} {a : Raw α} :
      HeadStep (Raw.ap (Raw.rule (.unary b)) a) (fill (oneSub a) b)
  | binary {b : Body 2} {a c : Raw α} :
      HeadStep (Raw.ap (Raw.ap (Raw.rule (.binary b)) a) c)
        (fill (twoSub a c) b)
  | left {f f' a : Raw α} : HeadStep f f' →
      HeadStep (Raw.ap f a) (Raw.ap f' a)

inductive NameHead {α : Type} (x : α) : Raw α → Prop where
  | base : NameHead x (Raw.name x)
  | app {f a : Raw α} : NameHead x f → NameHead x (Raw.ap f a)

inductive Exposes {α : Type} (x : α) : Raw α → Nat → Prop where
  | name {t : Raw α} : NameHead x t → Exposes x t 0
  | stored {b : Body 2} {a : Raw α} {m : Nat} :
      Exposes x a m → Exposes x (Raw.ap (Raw.rule (.binary b)) a) m
  | step {s t : Raw α} {m : Nat} :
      HeadStep s t → Exposes x t m → Exposes x s (m + 1)

def ExposesLE {α : Type} (x : α) (t : Raw α) (m : Nat) : Prop :=
  ∃ k, k ≤ m ∧ Exposes x t k

def bodyDepth {n : Nat} : Body n → Nat
  | .leaf _ => 0
  | .fork a b => Nat.max (bodyDepth a) (bodyDepth b) + 1

theorem NameHead.unique {α : Type} {x y : α} {t : Raw α}
    (hx : NameHead x t) (hy : NameHead y t) : x = y := by
  induction hx generalizing y with
  | base => cases hy; rfl
  | app hx ih =>
      cases hy with
      | app hy => exact ih hy

theorem headName_iff {α : Type} {x : α} {t : Raw α} :
    headName x t ↔ NameHead x t := by
  induction t with
  | name y =>
      constructor
      · intro h
        cases h
        exact .base
      · intro h
        cases h
        rfl
  | rule r =>
      constructor <;> intro h
      · cases h
      · cases h
  | ap f a ih _ =>
      constructor
      · intro h
        exact .app (ih.mp h)
      · intro h
        cases h with
        | app h => exact ih.mpr h

theorem HeadStep.no_name {α : Type} {x : α} {s t : Raw α}
    (h : NameHead x s) : ¬ HeadStep s t := by
  intro q
  have no : ∀ {s t : Raw α}, HeadStep s t → ¬ headName x s := by
    intro s t q
    induction q with
    | unary => simp [headName]
    | binary => simp [headName]
    | left q ih => exact ih
  exact no q (headName_iff.mpr h)

theorem NameHead.no_rule {α : Type} {x : α} {r : Tag} :
    ¬ NameHead x (Raw.rule r) := by
  intro h
  cases h

theorem NameHead.no_stored {α : Type} {x : α} {b : Body 2} {a : Raw α} :
    ¬ NameHead x (Raw.ap (Raw.rule (.binary b)) a) := by
  intro h
  cases h with
  | app h => exact (h.no_rule).elim

theorem HeadStep.no_rule {α : Type} {r : Tag} {t : Raw α} :
    ¬ HeadStep (Raw.rule r) t := by
  intro h
  cases h

theorem HeadStep.no_stored {α : Type} {b : Body 2} {a t : Raw α} :
    ¬ HeadStep (Raw.ap (Raw.rule (.binary b)) a) t := by
  intro h
  cases h with
  | left h => cases h

theorem HeadStep.unique {α : Type} {s t u : Raw α}
    (h : HeadStep s t) (q : HeadStep s u) : t = u := by
  induction h generalizing u with
  | unary =>
      cases q with
      | unary => rfl
      | left q => exact (q.no_rule).elim
  | binary =>
      cases q with
      | binary => rfl
      | left q => exact (q.no_stored).elim
  | @left f f' a h ih =>
      cases q with
      | left q => exact congrArg (fun z => Raw.ap z a) (ih q)
      | unary => exact (h.no_rule).elim
      | binary => exact (h.no_stored).elim

theorem Exposes.unique {α : Type} {x y : α} {t : Raw α} {m n : Nat}
    (h : Exposes x t m) (q : Exposes y t n) : x = y := by
  induction h generalizing y n with
  | name h =>
      cases q with
      | name q => exact h.unique q
      | stored q => exact (h.no_stored).elim
      | step step rest => exact (step.no_name h).elim
  | stored h ih =>
      cases q with
      | name q => exact (q.no_stored).elim
      | stored q => exact ih q
      | step step rest => exact (step.no_stored).elim
  | step step rest ih =>
      cases q with
      | name q => exact (step.no_name q).elim
      | stored q => exact (step.no_stored).elim
      | step step' rest' =>
          have same : _ = _ := step.unique step'
          subst same
          exact ih rest'

/- The application lemma and its tree-specialized companion are mutually
   recursive.  A head contraction lowers the cost bound.  Splitting a body
   lowers its depth at the same bound. -/
mutual
  theorem application_exposes {α : Type} (x : α) (bound : Nat)
      {p q : Raw α} {k : Nat} (h : Exposes x (Raw.ap p q) k) (hk : k ≤ bound) :
      ExposesLE x p bound ∨ ExposesLE x q bound := by
    cases h with
    | name h =>
        cases h with
        | app h =>
            exact .inl ⟨0, Nat.zero_le _, .name h⟩
    | stored h =>
        exact .inr ⟨_, hk, h⟩
    | @step s t m step rest =>
        cases step with
        | unary =>
            obtain ⟨i, j, hj, e⟩ := body_exposes x m _ (oneSub _) rest (Nat.le_refl _)
            have bound' : m ≤ bound := Nat.le_trans (Nat.le_succ m) hk
            cases i with
            | none => exact .inr ⟨j, Nat.le_trans hj bound', e⟩
            | some i => exact Empty.elim i
        | binary =>
            obtain ⟨i, j, hj, e⟩ := body_exposes x m _ (twoSub _ _) rest (Nat.le_refl _)
            have bound' : m ≤ bound := Nat.le_trans (Nat.le_succ m) hk
            cases i with
            | none =>
                exact .inl ⟨j, Nat.le_trans hj bound', .stored e⟩
            | some i =>
                cases i with
                | none => exact .inr ⟨j, Nat.le_trans hj bound', e⟩
                | some i => exact Empty.elim i
        | @left f f' a step =>
            obtain hp | hq := application_exposes x m rest (Nat.le_refl _)
            · obtain ⟨j, hj, e⟩ := hp
              exact .inl ⟨j + 1,
                Nat.le_trans (Nat.succ_le_succ hj) hk, .step step e⟩
            · obtain ⟨j, hj, e⟩ := hq
              exact .inr ⟨j, Nat.le_trans hj (Nat.le_trans (Nat.le_succ m) hk), e⟩
  termination_by (bound, 0)

  theorem body_exposes {α : Type} (x : α) (bound : Nat)
      {n : Nat} (b : Body n) (σ : V n → Raw α) {k : Nat}
      (h : Exposes x (fill σ b) k) (hk : k ≤ bound) :
      ∃ i, ExposesLE x (σ i) bound := by
    cases b with
    | leaf i => exact ⟨i, k, hk, h⟩
    | fork a b =>
        obtain hp | hq := application_exposes x bound h hk
        · obtain ⟨j, hj, e⟩ := hp
          obtain ⟨i, ei⟩ := body_exposes x bound a σ e hj
          exact ⟨i, ei⟩
        · obtain ⟨j, hj, e⟩ := hq
          obtain ⟨i, ei⟩ := body_exposes x bound b σ e hj
          exact ⟨i, ei⟩
  termination_by (bound, bodyDepth b)
  decreasing_by
    · subst_vars
      exact Prod.Lex.right _ (Nat.zero_lt_succ _)
    · subst_vars
      exact Prod.Lex.right _ (by
        simpa [bodyDepth] using
          (Nat.lt_succ_of_le (Nat.le_max_left (bodyDepth a) (bodyDepth b))))
    · subst_vars
      exact Prod.Lex.right _ (by
        simpa [bodyDepth] using
          (Nat.lt_succ_of_le (Nat.le_max_right (bodyDepth a) (bodyDepth b))))

end

theorem application_split {α : Type} (x : α) {p q : Raw α} {bound : Nat}
    (h : ExposesLE x (Raw.ap p q) bound) :
    ExposesLE x p bound ∨ ExposesLE x q bound := by
  obtain ⟨k, hk, h⟩ := h
  exact application_exposes x bound h hk

theorem body_split {α : Type} (x : α) {n : Nat} (b : Body n)
    (σ : V n → Raw α) {bound : Nat} (h : ExposesLE x (fill σ b) bound) :
    ∃ i, ExposesLE x (σ i) bound := by
  obtain ⟨k, hk, h⟩ := h
  exact body_exposes x bound b σ h hk

inductive AppTree (α : Type) where
  | leaf : α → AppTree α
  | app : AppTree α → AppTree α → AppTree α

def AppTree.graft {α β : Type} (l : α → Raw β) : AppTree α → Raw β
  | .leaf i => l i
  | .app a b => Raw.ap (graft l a) (graft l b)

theorem app_tree_leaf {α β : Type} (x : β) (l : α → Raw β)
    {t : AppTree α} {bound : Nat}
    (h : ExposesLE x (t.graft l) bound) :
    ∃ i, ExposesLE x (l i) bound := by
  induction t with
  | leaf i => exact ⟨i, h⟩
  | app a b iha ihb =>
      obtain ha | hb := application_split x h
      · exact iha ha
      · exact ihb hb

theorem no_exposes_rule {α : Type} (x : α) (r : Tag) (m : Nat) :
    ¬ Exposes x (Raw.rule r) m := by
  intro h
  cases h with
  | name h => exact h.no_rule
  | step step rest => exact step.no_rule

theorem not_two_exposures {α : Type} {x y : α} (different : x ≠ y)
    {t : Raw α} :
    ¬ (∃ m, Exposes x t m ∧ ∃ n, Exposes y t n) := by
  rintro ⟨m, hx, n, hy⟩
  exact different (Exposes.unique hx hy)

def identityTag : Tag := .unary (.leaf none)

theorem identity_exposes {α : Type} (x : α) :
    Exposes x (Raw.ap (Raw.rule identityTag) (Raw.name x)) 1 := by
  have h : Exposes x (fill (oneSub (Raw.name x)) (.leaf none)) 0 :=
    .name .base
  simpa [identityTag, fill, oneSub] using (Exposes.step (.unary) h)

def firstTag : Tag := .binary (.leaf none)

def secondTag : Tag := .binary (.leaf (some none))

theorem first_projection_exposes {α : Type} (x y : α) :
    Exposes x
      (Raw.ap (Raw.ap (Raw.rule firstTag) (Raw.name x)) (Raw.name y)) 1 := by
  have h : Exposes x
      (fill (twoSub (Raw.name x) (Raw.name y)) (.leaf none)) 0 := .name .base
  simpa [firstTag, fill, twoSub] using (Exposes.step (.binary) h)

theorem second_projection_exposes {α : Type} (x y : α) :
    Exposes y
      (Raw.ap (Raw.ap (Raw.rule secondTag) (Raw.name x)) (Raw.name y)) 1 := by
  have h : Exposes y
      (fill (twoSub (Raw.name x) (Raw.name y)) (.leaf (some none))) 0 := .name .base
  simpa [secondTag, fill, twoSub] using (Exposes.step (.binary) h)

theorem imported_controls :
    Complete [S, K] ∧ ¬ Complete [] ∧ ¬ Complete [Controls.I] :=
  ⟨sk_complete, empty_incomplete, Controls.identity_incomplete⟩

end FrontierResearch.BinaryBound

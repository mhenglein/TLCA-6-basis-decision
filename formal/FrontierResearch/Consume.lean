import FrontierResearch.Cancel

/-! The first rule to consume the fresh variable in a composition witness.
Only the head moves. Its unapplied operands remain literal application trees. -/
namespace FrontierResearch.Consume
open T Parallel Head Cancel

/-- Exactly the finite application trees on B and two older names. -/
inductive Tree (B : List Rule) : T 2 → Prop
  | name (i : V 2) : Tree B (var i)
  | atom {r : Rule} (h : r ∈ B) : Tree B (sub Empty.elim r.term)
  | ap {s a} : Tree B s → Tree B a → Tree B (s ⬝ a)

theorem from_closed (h : Built B p) : Tree B (sub Empty.elim p) := by
  induction h with
  | atom h => exact .atom h
  | ap _ _ f a => exact .ap f a

/-- A body of an input member, with zero or more leading binders left. -/
inductive TailOf (B : List Rule) : {n : Nat} → T n → Prop
  | body {n} (b : Body n) (h : (⟨n,b⟩ : Rule) ∈ B) : TailOf B b.term
  | binder {b : T (n+1)} : TailOf B b → TailOf B (lam b)

theorem tail_close (t : T n) (p : TailOf B t) : TailOf B (close n t) := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih (lam t) (.binder p)

/-- Only the left spine can contain a partially contracted rule.
Every stored argument and every argument on the right is a literal tree. -/
inductive Running (B : List Rule) : T 2 → Prop
  | name (i : V 2) : Running B (var i)
  | head {b : T (n+1)} {σ : V n → T 2} :
      TailOf B b → (∀ i, Tree B (σ i)) → Running B (lam (sub (liftSub σ) b))
  | ap {s a} : Running B s → Tree B a → Running B (s ⬝ a)

theorem body_tree (b : Body n) {σ : V n → T 2} (args : ∀ i, Tree B (σ i)) :
    Tree B (sub σ b.term) := by
  induction b with
  | leaf => exact args _
  | fork _ _ f a => exact .ap f a

theorem start {s : T 2} (p : Tree B s) : Running B s := by
  induction p with
  | name i => exact .name i
  | ap _ a f _ => exact .ap f a
  | @atom r h =>
    have aux : ∀ u : T 0, TailOf B u → Running B (sub Empty.elim u) := by
      intro u tail
      cases tail with
      | binder t => exact .head t (fun i => Empty.elim i)
      | body b mem => exact (no_nullary ⟨0,b⟩ rfl).elim
    exact aux _ (tail_close r.body.term (TailOf.body r.body h))

theorem resume {t : T n} (tail : TailOf B t) {σ : V n → T 2}
    (args : ∀ i, Tree B (σ i)) : Running B (sub σ t) := by
  cases tail with
  | body b _ => exact start (body_tree b args)
  | binder h => exact .head h args

theorem advance {s t} (p : Move s t) (h : Running B s) : Running B t := by
  induction p with
  | left _ ih =>
    cases h with
    | ap f a => exact .ap (ih f) a
  | beta b a =>
    cases h with
    | ap f arg =>
      cases f with
      | @head n b σ tail args =>
        rw [plug_sub]
        apply resume tail
        intro i
        cases i with
        | none => exact arg
        | some j => exact args j

/-- Insert x as the newest argument. No older tree can mention x. -/
def give (σ : V n → T 2) : V (n+1) → T 3 :=
  cons x (fun i => sub keep (σ i))

def TakesLast (B : List Rule) : Prop :=
  ∃ (n : Nat) (b : Body (n+1)) (σ : V n → T 2),
    (⟨n+1,b⟩ : Rule) ∈ B ∧ (∀ i, Tree B (σ i)) ∧ Conv (sub (give σ) b.term) target

theorem last_binder {b : T 3} (h : Running B (lam b))
    (eq : Conv (sub keep (lam b) ⬝ x) target) : TakesLast B := by
  cases h with
  | @head n body σ tail args =>
    change Conv (sub keep (sub σ (lam body)) ⬝ x) target at eq
    rw [sub_sub] at eq
    have r : Conv (sub (give σ) body) target :=
      (Conv.beta body x (fun i => sub keep (σ i))).symm.trans eq
    cases tail with
    | body t mem => exact ⟨_,t,σ,mem,args,r⟩
    | binder _ =>
      obtain ⟨_, path, hd⟩ := expose r (.push .base)
      rw [sub] at path
      cases path with
      | refl => cases hd
      | more step _ => cases step

theorem early (t : T 3) (h : Spine (n := 3) (some none) (t ⬝ x) 1)
    (eq : Conv (t ⬝ x) target) : False := by
  cases h with
  | push h =>
    cases h
    have r := expose_name (conv_head_cancel eq).symm
    have q : Spine (n := 3) (some (some none)) (g ⬝ x) 1 := .push .base
    cases (q.bare r).1

theorem first {s t : T 3} (path : Path s t)
    (hd : Spine (n := 3) (some none) t 1) (eq : Conv s target) :
    ∀ a : T 2, Running B a → s = sub keep a ⬝ x → TakesLast B := by
  induction path with
  | refl s =>
    intro a _ hs
    subst s
    exact (early _ hd eq).elim
  | @more s u t step rest ih =>
    intro a running hs
    subst s
    rcases cases_head a with ⟨v, p⟩ | ⟨b, rfl⟩ | ⟨i, k, h⟩
    · have k : Move (sub keep a ⬝ x) (sub keep v ⬝ x) := .left (p.substitute keep)
      have e := (steps_conv (Path.more step (.refl _)).steps).symm.trans eq
      exact ih hd e v (advance p running) (step.unique k)
    · exact last_binder running eq
    · have b : Spine (n := 3) (some i) (keep i) 0 := .base
      exact ((Spine.push (h.substitute (σ := keep) b)).stuck step).elim

theorem extract_last {a : T 2} (built : Tree B a)
    (eq : Conv (sub keep a ⬝ x) target) : TakesLast B := by
  obtain ⟨_, p, h⟩ := expose eq (.push .base)
  exact first p h eq a (start built) rfl

/-- Closed composition with f outermost, g next, and x innermost. -/
def composition : T 0 :=
  lam (lam (lam (var (some (some none)) ⬝ (var (some none) ⬝ var none))))

theorem required (h : Complete B) : TakesLast B := by
  obtain ⟨p, hp, eq⟩ := h composition
  apply extract_last (.ap (.ap (from_closed hp) (.name none)) (.name (some none)))
  have e := conv_substitute eq (Empty.elim : V 0 → T 2)
  refine (Conv.ap (conv_substitute (.ap (.ap e (.refl _)) (.refl _)) keep) (.refl _)).trans ?_
  let b : T 3 := var (some (some none)) ⬝ (var (some none) ⬝ var none)
  exact .trans (.ap (.ap (Conv.beta (m := 0) (lam (lam b)) f Empty.elim) (.refl g)) (.refl x))
    (.trans (.ap (Conv.beta (m := 1) (lam b) g (cons f Empty.elim)) (.refl x))
      (Conv.beta (m := 2) b x (cons g (cons f Empty.elim))))

end FrontierResearch.Consume

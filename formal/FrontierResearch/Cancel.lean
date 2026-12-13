import FrontierResearch.Head

/-! Cancel a repeated context on the path to f (g x).
The newest free variable of each context marks all its holes. Filling the
context preserves both older names. There is no linearity restriction. -/
namespace FrontierResearch.Cancel
open T Parallel Head

abbrev x : T 3 := var none
abbrev f : T 3 := var (some none)
abbrev g : T 3 := var (some (some none))

def keep : V 2 → T 3 := fun i => var (some i)

def fill (a : T 3) (t : T 3) : T 3 := sub (cons t keep) a

theorem fill_var : fill (var none : T 3) t = t := rfl
theorem fill_old (i : V 2) : fill (@var 3 (some i)) t = @var 3 (some i) := rfl

theorem fill_fill (a b : T 3) (t : T 3) :
    fill a (fill b t) = fill (fill a b) t := by
  unfold fill
  rw [sub_sub]
  congr 1
  funext i
  cases i <;> rfl

theorem fill_refl (a : T 3) : fill a x = a := by
  unfold fill
  have e : cons x keep = (fun i => var (id i) : V 3 → T 3) := by
    funext i
    cases i <;> rfl
  rw [e, sub_renaming, ren_id]

theorem fill_ap (a b t : T 3) : fill (a ⬝ b) t = fill a t ⬝ fill b t := rfl

theorem step_head_cancel {i : V n} {a : T n} {t : T n}
    (h : Step (var i ⬝ a) t) :
    ∃ b, t = var i ⬝ b ∧ Step a b := by
  cases h with
  | ap hf ha =>
    cases hf with
    | name => exact ⟨_, rfl, ha⟩

theorem steps_head_cancel_aux {s t : T n} (h : Steps s t) :
    ∀ (i : V n) (a : T n), s = var i ⬝ a →
      ∃ b, t = var i ⬝ b ∧ Steps a b := by
  induction h with
  | refl =>
    intro i a hs
    cases hs
    exact ⟨a, rfl, .refl _⟩
  | more p _ ih =>
    intro i a hs
    obtain ⟨b, hb, tail⟩ := step_head_cancel (hs ▸ p)
    obtain ⟨c, hc, rest⟩ := ih i b hb
    exact ⟨c, hc, .more tail rest⟩

theorem steps_head_cancel {i : V n} {a : T n} {t : T n}
    (h : Steps (var i ⬝ a) t) :
    ∃ b, t = var i ⬝ b ∧ Steps a b :=
  steps_head_cancel_aux h i a rfl

theorem beta_conv {b : T (n+1)} {a : T n} :
    Conv (lam b ⬝ a) (plug b a) := by
  have h := Conv.beta b a (fun i => var i)
  have hs : sub (fun i => var i) (lam b) = lam b := by
    rw [sub_renaming]
    change ren id (lam b) = lam b
    exact ren_id _
  have hr : sub (cons a (fun i => var i)) b = plug b a := by
    rfl
  rw [hs, hr] at h
  exact h

theorem step_conv {a b : T n} (h : Step a b) : Conv a b := by
  induction h with
  | name => exact .refl _
  | ap _ _ ihf iha => exact .ap ihf iha
  | lam _ ih => exact .lam ih
  | beta _ _ ihf iha =>
    exact .trans (.ap (.lam ihf) iha) beta_conv

theorem steps_conv {a b : T n} (h : Steps a b) : Conv a b := by
  induction h with
  | refl => exact .refl _
  | more p _ ih => exact .trans (step_conv p) ih

theorem conv_head_cancel {i : V n} {a b : T n}
    (h : Conv (var i ⬝ a) (var i ⬝ b)) : Conv a b := by
  obtain ⟨d, left, right⟩ := common h
  obtain ⟨u, eu, p⟩ := steps_head_cancel left
  obtain ⟨v, ev, q⟩ := steps_head_cancel right
  have huv : u = v := by cases (ev.symm.trans eu); rfl
  cases huv
  exact Conv.trans (steps_conv p) (Conv.symm (steps_conv q))

theorem steps_substitute {s t : T m} (h : Steps s t) (σ : V m → T n) :
    Steps (sub σ s) (sub σ t) := by
  induction h with
  | refl => exact .refl _
  | more p _ ih =>
    exact .more (p.substitute (fun i => .refl _)) ih

theorem conv_substitute {s t : T m} (h : Conv s t) (σ : V m → T n) :
    Conv (sub σ s) (sub σ t) := by
  obtain ⟨d, left, right⟩ := common h
  exact Conv.trans (steps_conv (steps_substitute left σ))
    (Conv.symm (steps_conv (steps_substitute right σ)))

theorem fill_steps (a : T 3) {u v : T 3} (h : Steps u v) :
    Steps (fill a u) (fill a v) := by
  induction h with
  | refl => exact .refl _
  | more p _ ih =>
    refine .more ?_ ih
    unfold fill
    apply (Step.refl a).substitute
    intro i
    cases i with
    | none => exact p
    | some => exact .refl _

theorem fill_conv (a : T 3) {u v : T 3} (h : Conv u v) :
    Conv (fill a u) (fill a v) := by
  obtain ⟨_, p, q⟩ := common h
  exact (steps_conv (fill_steps a p)).trans (steps_conv (fill_steps a q)).symm

abbrev target := f ⬝ (g ⬝ x)

/-- A cannot identify two arguments. We only need the case with one argument x. -/
theorem recover {a c m : T 3} (eq : Conv (fill a (fill c a)) target)
    (e : Conv (fill a m) a) : Conv m x := by
  have h : Conv (fill (fill a (fill c a)) m) (f ⬝ (g ⬝ m)) :=
    conv_substitute eq (cons m keep)
  rw [← fill_fill, ← fill_fill] at h
  have r := h.symm.trans ((fill_conv a (fill_conv c e)).trans eq)
  exact conv_head_cancel (conv_head_cancel r)

/-- Ignore exactly k arguments before returning the given open term. -/
def pad : Nat → T 3 → T 3
  | 0, a => a
  | k+1, a => pad k (lam (wk a))

theorem pad_succ (k : Nat) (a : T 3) :
    pad (k+1) a = lam (wk (pad k a)) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (lam (wk a))

theorem ignore_arg (a b : T 3) : Conv (lam (wk a) ⬝ b) a := by
  have h : plug (wk a) b = a := by
    unfold plug wk
    erw [sub_ren]
    change sub (fun i => var (id i)) a = a
    rw [sub_renaming, ren_id]
  have p := beta_conv (b := wk a) (a := b)
  rw [h] at p
  exact p

theorem eat_pad {v k} (p : Spine (n := 3) none v k) (a : T 3) :
    Conv (fill v (pad k a)) a := by
  induction p generalizing a with
  | base => exact .refl _
  | push _ ih =>
    exact .trans (.ap (ih (lam (wk a))) (.refl _)) (ignore_arg _ _)

theorem no_extra {a c v : T 3} {k} (eq : Conv (fill a (fill c a)) target)
    (path : Path a v) (head : Spine (n := 3) none v (k+1)) : False := by
  have h : Conv (fill a (pad (k+1) a)) a :=
    (steps_conv (path.substitute (cons (pad (k+1) a) keep)).steps).trans (eat_pad head a)
  have r := expose_name (recover eq h)
  rw [pad_succ] at r
  cases r with
  | more step _ => cases step

theorem same_spine {i j : V n} {v w : T n} {k l}
    (h : Spine i v k) (p : Path v w) (e : Spine j w l) : i = j ∧ k = l := by
  cases p with
  | more move _ => exact (h.stuck move).elim
  | refl =>
    induction h generalizing l with
    | base => cases e; exact ⟨rfl, rfl⟩
    | push _ ih =>
      cases e with
      | push q =>
        obtain ⟨rfl, rfl⟩ := ih q
        exact ⟨rfl, rfl⟩

/-- A placeholder replaced by f v can never reappear as a bare head. -/
theorem protected_x (q v : T 3) : ¬ Conv (fill q (f ⬝ v)) x := by
  intro eq
  obtain ⟨_, j, k, _, head, rest⟩ := trace (σ := cons (f ⬝ v) keep)
    (s := q) (expose_name eq) .base
  cases j with
  | none =>
    have e : Spine (n := 3) (some none) (cons (f ⬝ v) keep none) 1 := .push .base
    have bad := ((head.substitute (σ := cons (f ⬝ v) keep) e).bare rest).2
    cases bad
  | some i =>
    have e : Spine (n := 3) (some i) (cons (f ⬝ v) keep (some i)) 0 := .base
    have bad := ((head.substitute (σ := cons (f ⬝ v) keep) e).bare rest).2
    cases bad

/-- For the same substitution a g head must come from g itself. -/
theorem protected_g (q v : T 3) : ¬ Conv (fill q (f ⬝ v)) (g ⬝ x) := by
  intro eq
  obtain ⟨_, path, dest⟩ := expose eq (.push .base)
  obtain ⟨w, j, k, source, head, rest⟩ := trace (σ := cons (f ⬝ v) keep) (s := q) path dest
  cases j with
  | none =>
    have e : Spine (n := 3) (some none) (cons (f ⬝ v) keep none) 1 := .push .base
    have bad := (same_spine (head.substitute (σ := cons (f ⬝ v) keep) e) rest dest).1
    cases bad
  | some i =>
    have e : Spine (n := 3) (some i) (cons (f ⬝ v) keep (some i)) 0 := .base
    obtain ⟨index, arity⟩ := same_spine (head.substitute (σ := cons (f ⬝ v) keep) e) rest dest
    rw [Nat.zero_add] at arity
    cases index
    cases arity
    cases head with
    | @push _ a _ h =>
      cases h
      have p := steps_conv (source.substitute (cons (f ⬝ v) keep)).steps
      exact protected_x a v (conv_head_cancel (p.symm.trans eq))

theorem no_f {a c v : T 3} (eq : Conv (fill a (fill c a)) target)
    (path : Path a (f ⬝ v)) : False := by
  have outer := steps_conv (path.substitute (cons (fill c a) keep)).steps
  have e : Conv (fill v (fill c a)) (g ⬝ x) :=
    conv_head_cancel (n := 3) (i := some none) (outer.symm.trans eq)
  rw [fill_fill] at e
  exact protected_g (fill v c) v ((fill_conv _ (steps_conv path.steps)).symm.trans e)

/-- Cancellation for arbitrary repeated contexts. Only the newest variable
is substituted. All occurrences of it, including under lambdas, are holes. -/
theorem cancel {a c : T 3} (eq : Conv (fill a (fill c a)) (f ⬝ (g ⬝ x))) :
    Path a x := by
  obtain ⟨_, path, dest⟩ := expose eq (.push .base)
  obtain ⟨u, j, k, source, head, rest⟩ := trace (σ := cons (fill c a) keep) (s := a) path dest
  cases j with
  | none =>
    cases k with
    | zero => cases head; exact source
    | succ => exact (no_extra eq source head).elim
  | some i =>
    have e : Spine (n := 3) (some i) (cons (fill c a) keep (some i)) 0 := .base
    obtain ⟨index, arity⟩ := same_spine (head.substitute (σ := cons (fill c a) keep) e) rest dest
    rw [Nat.zero_add] at arity
    cases index
    cases arity
    cases head with
    | push h => cases h; exact (no_f eq source).elim

/-- Each test appears outside the rest and at every hole of the rest. -/
def wrap : List (T 3) → T 3 → T 3
  | [], b => b
  | a :: as, b => fill a (fill (wrap as b) a)

def Pass (as : List (T 3)) : Prop := ∀ a ∈ as, Path a x

theorem strip_one {a : T 3} (h : Path a x) (b : T 3) :
    Conv (fill a (fill b a)) b := by
  have outer : Conv (fill a (fill b a)) (fill b a) :=
    steps_conv (h.substitute (cons (fill b a) keep)).steps
  have inner := fill_conv b (steps_conv h.steps)
  rw [fill_refl] at inner
  exact outer.trans inner

/-- Successful tests leave any inner expression unchanged up to conversion. -/
theorem strip_all {as : List (T 3)} (h : Pass as) (b : T 3) :
    Conv (wrap as b) b := by
  induction as with
  | nil => exact .refl _
  | cons a as ih =>
    exact (strip_one (h a (.head _)) (wrap as b)).trans (ih fun t ht => h t (.tail _ ht))

/-- Extract every test from the very same instance. -/
theorem extract {as : List (T 3)} {b : T 3} (h : Conv (wrap as b) target) :
    Pass as := by
  induction as with
  | nil => intro t ht; cases ht
  | cons a as ih =>
    have pa : Path a x := cancel (c := wrap as b) h
    have rest := ih ((strip_one pa (wrap as b)).symm.trans h)
    intro t ht
    cases ht with
    | head => exact pa
    | tail _ e => exact rest t e

theorem wrap_iff (as : List (T 3)) (b : T 3) :
    Conv (wrap as b) (f ⬝ (g ⬝ x)) ↔ Pass as ∧ Conv b (f ⬝ (g ⬝ x)) := by
  constructor
  · intro h
    have p := extract h
    exact ⟨p, (strip_all p b).symm.trans h⟩
  · rintro ⟨p, q⟩
    exact (strip_all p b).trans q

/-- Two occurrences of the hole, including one under a binder. -/
theorem repeated_hole : Conv (wrap [lam (wk x) ⬝ x] target) target := by
  apply strip_all
  intro t ht
  cases ht with
  | head => exact expose_name (ignore_arg x x)
  | tail _ e => cases e

theorem applied_hole (b : T 3) : ¬ Conv (wrap [x ⬝ x] b) target := by
  intro h
  have p := extract h (x ⬝ x) (.head _)
  have e : Spine (n := 3) none (x ⬝ x) 1 := .push .base
  cases (e.bare p).1

theorem missing_hole (b : T 3) : ¬ Conv (wrap [f] b) target := by
  intro h
  have p := extract h f (.head _)
  have e : Spine (n := 3) (some none) f 0 := .base
  cases (e.bare p).2

end FrontierResearch.Cancel

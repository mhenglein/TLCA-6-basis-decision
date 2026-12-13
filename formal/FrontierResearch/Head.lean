import FrontierResearch.Parallel

/-! Weak head normalization. Record the work of a parallel contraction as a
function of the future costs of the free variables. Substitution composes
these functions, even when the argument is erased or used many times. -/
namespace FrontierResearch.Head
open T Parallel

abbrev Cost (n : Nat) := (V n → Nat) → Nat

def extend (a : Nat) (c : V n → Nat) : V (n+1) → Nat
  | none => a
  | some i => c i

inductive Measured : {n : Nat} → T n → T n → Cost n → Prop
  | name (i : V n) : Measured (var i) (var i) (fun c => c i)
  | ap {s s' t t' : T n} {f g} : Measured s s' f → Measured t t' g →
      Measured (s ⬝ t) (s' ⬝ t') (fun c => f c + g c)
  | lam {s t : T (n+1)} {f} : Measured s t f →
      Measured (.lam s) (.lam t) (fun c => f (extend 0 c))
  | beta {s s' : T (n+1)} {t t' : T n} {f g} : Measured s s' f → Measured t t' g →
      Measured (.lam s ⬝ t) (plug s' t') (fun c => f (extend (g c) c) + 1)

theorem measure {s t : T n} (h : Step s t) : ∃ w, Measured s t w := by
  induction h with
  | name i => exact ⟨_, .name i⟩
  | ap _ _ ih ik =>
    obtain ⟨_, p⟩ := ih
    obtain ⟨_, q⟩ := ik
    exact ⟨_, .ap p q⟩
  | lam _ ih =>
    obtain ⟨_, p⟩ := ih
    exact ⟨_, .lam p⟩
  | beta _ _ ih ik =>
    obtain ⟨_, p⟩ := ih
    obtain ⟨_, q⟩ := ik
    exact ⟨_, .beta p q⟩

theorem Measured.forget {s t : T n} (p : Measured s t w) : Step s t := by
  induction p with
  | name => exact .name _
  | ap _ _ ih ik => exact .ap ih ik
  | lam _ ih => exact .lam ih
  | beta _ _ ih ik => exact .beta ih ik

theorem extend_up (ρ : V m → V n) (c : V n → Nat) (a : Nat) :
    (fun i => extend a c (up ρ i)) = extend a (fun i => c (ρ i)) := by
  funext i
  cases i <;> rfl

theorem Measured.rename {s t : T m} {w} (p : Measured s t w) (ρ : V m → V n) :
    Measured (ren ρ s) (ren ρ t) (fun c => w (fun i => c (ρ i))) := by
  induction p generalizing n with
  | name => exact .name _
  | ap _ _ ih ik => exact .ap (ih ρ) (ik ρ)
  | lam _ ih =>
    have h := Measured.lam (ih (up ρ))
    simp only [extend_up] at h
    exact h
  | beta _ _ ih ik =>
    rw [ren_plug]
    have h := Measured.beta (ih (up ρ)) (ik ρ)
    simp only [extend_up] at h
    exact h

def liftCost (w : V m → Cost n) : V (m+1) → Cost (n+1)
  | none => fun c => c none
  | some i => fun c => w i (fun j => c (some j))

theorem liftMeasured {σ τ : V m → T n} {w}
    (p : ∀ i, Measured (σ i) (τ i) (w i)) :
    ∀ i, Measured (liftSub σ i) (liftSub τ i) (liftCost w i) := by
  intro i
  cases i with
  | none => exact .name _
  | some i => exact (p i).rename (n := n+1) some

theorem extend_lift (w : V m → Cost n) (c : V n → Nat) (a : Nat) :
    (fun i => liftCost w i (extend a c)) = extend a (fun i => w i c) := by
  funext i
  cases i <;> rfl

theorem Measured.substitute {s t : T m} {f} (p : Measured s t f)
    {σ τ : V m → T n} {w : V m → Cost n}
    (e : ∀ i, Measured (σ i) (τ i) (w i)) :
    Measured (sub σ s) (sub τ t) (fun c => f (fun i => w i c)) := by
  induction p generalizing n with
  | name i => exact e i
  | ap _ _ ih ik => exact .ap (ih e) (ik e)
  | lam _ ih =>
    have h := Measured.lam (ih (liftMeasured e))
    simp only [extend_lift] at h
    exact h
  | beta _ _ ih ik =>
    rw [sub_plug]
    have h := Measured.beta (ih (liftMeasured e)) (ik e)
    simp only [extend_lift] at h
    exact h

theorem measured_plug {s s' : T (n+1)} {t t' : T n} {f g}
    (p : Measured s s' f) (q : Measured t t' g) :
    Measured (plug s t) (plug s' t') (fun c => f (extend (g c) c)) := by
  let w : V (n+1) → Cost n := fun i c => extend (g c) c i
  have e : ∀ i, Measured (cons t (@var n) i) (cons t' (@var n) i) (w i) := by
    intro i
    cases i with
    | none => exact q
    | some i => exact .name i
  exact p.substitute e

/-- Contract just the first redex on the outer application spine. -/
inductive Move : T n → T n → Prop
  | beta (s : T (n+1)) (t : T n) : Move (.lam s ⬝ t) (plug s t)
  | left {s t a} : Move s t → Move (s ⬝ a) (t ⬝ a)

inductive Path : T n → T n → Prop
  | refl (s) : Path s s
  | more {s t u} : Move s t → Path t u → Path s u

theorem Path.trans {s t u : T n} (p : Path s t) (q : Path t u) : Path s u := by
  induction p with
  | refl => exact q
  | more h _ ih => exact .more h (ih q)

/-- A parallel step that leaves the head redex alone. -/
inductive Inside : T n → T n → Prop
  | name (i : V n) : Inside (var i) (var i)
  | lam {s t : T (n+1)} : Step s t → Inside (.lam s) (.lam t)
  | ap {s s' t t' : T n} : Inside s s' → Step t t' → Inside (s ⬝ t) (s' ⬝ t')

theorem split {s t : T n} {w} (p : Measured s t w) :
    Inside s t ∨ ∃ u w', Move s u ∧ Measured u t w' ∧ ∀ c, w' c < w c := by
  induction p with
  | name => exact .inl (.name _)
  | lam h _ => exact .inl (.lam h.forget)
  | beta p q _ _ =>
    exact .inr ⟨_, _, .beta _ _, measured_plug p q, fun _ => Nat.lt_succ_self _⟩
  | ap _ q ih _ =>
    rcases ih with h | ⟨_, _, move, rest, dec⟩
    · exact .inl (.ap h q.forget)
    · exact .inr ⟨_, _, .left move, .ap rest q, fun c => Nat.add_lt_add_right (dec c) _⟩

theorem factor_measured {s t : T n} {w} (p : Measured s t w) :
    ∃ u, Path s u ∧ Inside u t := by
  rcases split p with h | ⟨u, g, move, rest, dec⟩
  · exact ⟨_, .refl _, h⟩
  · obtain ⟨v, steps, inside⟩ := factor_measured rest
    exact ⟨v, .more move steps, inside⟩
termination_by w (fun _ => 0)
decreasing_by exact dec _

theorem factor {s t : T n} (p : Step s t) : ∃ u, Path s u ∧ Inside u t := by
  obtain ⟨_, h⟩ := measure p
  exact factor_measured h

theorem commute {s t u : T n} (p : Inside s t) (q : Move t u) :
    ∃ v, Move s v ∧ Step v u := by
  induction q generalizing s with
  | beta =>
    cases p with
    | ap f a =>
      cases f with
      | lam b => exact ⟨_, .beta _ _, b.plug a⟩
  | left _ ih =>
    cases p with
    | ap f a =>
      obtain ⟨_, move, rest⟩ := ih f
      exact ⟨_, .left move, .ap rest a⟩

theorem pull_path {s t u : T n} (p : Step s t) (q : Path t u) :
    ∃ v, Path s v ∧ Inside v u := by
  induction q generalizing s with
  | refl => exact factor p
  | more h _ ih =>
    obtain ⟨_, initial, rem⟩ := factor p
    obtain ⟨_, move, rest⟩ := commute rem h
    obtain ⟨_, suffix, result⟩ := ih rest
    exact ⟨_, initial.trans (.more move suffix), result⟩

/-- A neutral term with a particular head and number of arguments. -/
inductive Spine (i : V n) : T n → Nat → Prop
  | base : Spine i (var i) 0
  | push {t a k} : Spine i t k → Spine i (t ⬝ a) (k+1)

theorem Spine.backward {i : V n} {s t k} (h : Spine i t k) (p : Inside s t) :
    Spine i s k := by
  induction h generalizing s with
  | base => cases p; exact .base
  | push _ ih =>
    cases p with
    | ap f _ => exact .push (ih f)

theorem Spine.forward {i : V n} {s t k} (h : Spine i s k) (p : Step s t) :
    Spine i t k := by
  induction h generalizing t with
  | base => cases p; exact .base
  | push h ih =>
    cases p with
    | ap f _ => exact .push (ih f)
    | beta => cases h

theorem reach {i : V n} {s t k} (p : Steps s t) (h : Spine i t k) :
    ∃ u, Path s u ∧ Spine i u k := by
  induction p with
  | refl => exact ⟨_, .refl _, h⟩
  | more step _ ih =>
    obtain ⟨_, initial, target⟩ := ih h
    obtain ⟨_, path, rest⟩ := pull_path step initial
    exact ⟨_, path, target.backward rest⟩

/-- Conversion to a variable-headed term guarantees termination of weak
head reduction with that variable and argument count. Arguments may loop. -/
theorem expose {i : V n} {s t k} (p : Conv s t) (h : Spine i t k) :
    ∃ u, Path s u ∧ Spine i u k := by
  obtain ⟨_, a, b⟩ := common p
  apply reach a
  clear a p
  induction b with
  | refl => exact h
  | more q _ ih => exact ih (h.forward q)

theorem expose_name {i : V n} {s} (p : Conv s (var i)) : Path s (var i) := by
  obtain ⟨_, steps, shape⟩ := expose p .base
  cases shape
  exact steps

theorem Move.step {s t : T n} (p : Move s t) : Step s t := by
  induction p with
  | beta => exact .beta (.refl _) (.refl _)
  | left _ ih => exact .ap ih (.refl _)

theorem Path.steps {s t : T n} (p : Path s t) : Steps s t := by
  induction p with
  | refl => exact .refl _
  | more h _ ih => exact .more h.step ih

theorem Move.unique {s t u : T n} (p : Move s t) (q : Move s u) : t = u := by
  induction p generalizing u with
  | beta =>
    cases q with
    | beta => rfl
    | left h => cases h
  | left p ih =>
    cases q with
    | beta => cases p
    | left q => rw [ih q]

theorem Move.substitute {s t : T m} (p : Move s t) (σ : V m → T n) :
    Move (sub σ s) (sub σ t) := by
  induction p with
  | beta =>
    rw [sub_plug]
    exact .beta _ _
  | left _ ih => exact .left ih

theorem Path.substitute {s t : T m} (p : Path s t) (σ : V m → T n) :
    Path (sub σ s) (sub σ t) := by
  induction p with
  | refl => exact .refl _
  | more h _ ih => exact .more (h.substitute σ) ih

theorem Spine.stuck {i : V n} {s t k} (h : Spine i s k) (p : Move s t) : False := by
  induction h generalizing t with
  | base => cases p
  | push h ih =>
    cases p with
    | beta => cases h
    | left g => exact ih g

theorem cases_head (s : T n) :
    (∃ t, Move s t) ∨ (∃ b, s = lam b) ∨ (∃ i k, Spine i s k) := by
  induction s with
  | var i => exact .inr (.inr ⟨i, _, .base⟩)
  | lam b => exact .inr (.inl ⟨b, rfl⟩)
  | ap f a ih _ =>
    rcases ih with ⟨_, h⟩ | ⟨_, rfl⟩ | ⟨_, _, h⟩
    · exact .inl ⟨_, .left h⟩
    · exact .inl ⟨_, .beta _ _⟩
    · exact .inr (.inr ⟨_, _, .push h⟩)

/-- Before an instance reaches a free head, the uninstantiated term itself
must have exposed a variable. Keep the residual path after that point. -/
theorem trace {σ : V m → T n} {s : T m} {t : T n} {i k}
    (p : Path (sub σ s) t) (h : Spine i t k) :
    ∃ u j l, Path s u ∧ Spine j u l ∧ Path (sub σ u) t := by
  generalize he : sub σ s = a at p
  induction p generalizing s with
  | refl =>
    subst_vars
    rcases cases_head s with ⟨_, step⟩ | ⟨_, rfl⟩ | ⟨_, _, head⟩
    · exact (h.stuck (step.substitute σ)).elim
    · cases h
    · exact ⟨_, _, _, .refl _, head, .refl _⟩
  | more move rest ih =>
    rcases cases_head s with ⟨v, step⟩ | ⟨_, rfl⟩ | ⟨_, _, head⟩
    · have e := step.substitute σ
      rw [he] at e
      obtain ⟨_, _, _, part, head, last⟩ := ih h (e.unique move)
      exact ⟨_, _, _, .more step part, head, last⟩
    · rw [← he] at move
      cases move
    · exact ⟨_, _, _, .refl _, head, he.symm ▸ Path.more move rest⟩

theorem Spine.substitute {i : V m} {s k} (p : Spine i s k)
    {σ : V m → T n} {j l} (q : Spine j (σ i) l) :
    Spine j (sub σ s) (l + k) := by
  induction p with
  | base => exact q
  | push _ ih => exact .push ih

theorem Spine.bare {i j : V n} {s k} (h : Spine i s k) (p : Path s (var j)) :
    k = 0 ∧ i = j := by
  cases p with
  | refl => cases h; exact ⟨rfl, rfl⟩
  | more move _ => exact (h.stuck move).elim

end FrontierResearch.Head

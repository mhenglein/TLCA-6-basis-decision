import FrontierResearch.Rules

/-! Literal application trees for the two marked operators. Their laws
hold for all operands, not only those produced by the translation. -/
namespace FrontierResearch.Machine
open T Force Tests

abbrev j₁ : V 4 := some (some (some none))
abbrev j₂ : V 4 := some (some none)
abbrev j₃ : V 4 := some none
abbrev j₄ : V 4 := none

def marker : Row := name (r mark)
def select (j : V 4) : Row := .fork (name Tests.g) (name (q j))
def A : Row := .fork (.fork (select j₁) marker) marker
def B : Row := .fork (select j₂) marker
def D : Row := .fork (.fork (select j₃) marker) marker
def E : Row := .fork (select j₄) marker
def codeK : Row := .fork A D
def codeS : Row := .fork A (.fork B E)

abbrev Env := V 12 → T 0
abbrev run (σ : Env) (t : Row) := Guard.test σ t
abbrev H (σ : Env) := run σ marker

variable {σ : Env}

/-- All six arguments are present. The last one chooses the payload. -/
theorem dispatch (data : Data σ) (act : Act (wk (σ Tests.g))) (t u v w x : T 1) :
    Conv (wk (σ Tests.g) ⬝ t ⬝ u ⬝ v ⬝ w ⬝ x ⬝ H σ)
      (t ⬝ (w ⬝ x) ⬝ (v ⬝ w ⬝ x) ⬝ w ⬝ (v ⬝ x ⬝ u ⬝ (w ⬝ x ⬝ u) ⬝ u)) := by
  let args := pack t u v w x
  let p := sub (cons (H σ) args) payload.term
  exact (act args (H σ)).trans (data.six mark (pack6 p args))

def four (a b c d : T 1) : V 4 → T 1 :=
  cons d (cons c (cons b (cons a Empty.elim)))

theorem branch (data : Data σ) (act : Act (wk (σ Tests.g))) (j : V 4)
    (u v w x : T 1) :
    Conv (run σ (select j) ⬝ u ⬝ v ⬝ w ⬝ x ⬝ H σ)
      (four (w ⬝ x) (v ⬝ w ⬝ x) w (v ⬝ x ⬝ u ⬝ (w ⬝ x ⬝ u) ⬝ u) j) := by
  have p := dispatch data act (wk (σ (q j))) u v w x
  exact p.trans (data.four j (four (w ⬝ x) (v ⬝ w ⬝ x) w
    (v ⬝ x ⬝ u ⬝ (w ⬝ x ⬝ u) ⬝ u)))

theorem a_law (data : Data σ) (act : Act (wk (σ Tests.g))) (c x : T 1) :
    Conv (run σ A ⬝ c ⬝ x ⬝ H σ) (c ⬝ x) :=
  branch data act j₁ (H σ) (H σ) c x

theorem b_law (data : Data σ) (act : Act (wk (σ Tests.g))) (c x y : T 1) :
    Conv (run σ B ⬝ c ⬝ x ⬝ y ⬝ H σ) (c ⬝ x ⬝ y) :=
  branch data act j₂ (H σ) c x y

theorem d_law (data : Data σ) (act : Act (wk (σ Tests.g))) (x y : T 1) :
    Conv (run σ D ⬝ x ⬝ y ⬝ H σ) x :=
  branch data act j₃ (H σ) (H σ) x y

theorem e_law (data : Data σ) (act : Act (wk (σ Tests.g))) (f g x : T 1) :
    Conv (run σ E ⬝ f ⬝ g ⬝ x ⬝ H σ) (f ⬝ x ⬝ H σ ⬝ (g ⬝ x ⬝ H σ) ⬝ H σ) :=
  branch data act j₄ (H σ) f g x

theorem send {t u : T 1} (p : Conv t u) (v h : T 1) :
    Conv (t ⬝ v ⬝ h) (u ⬝ v ⬝ h) := .ap (.ap p (.refl _)) (.refl _)

theorem k_law (data : Data σ) (act : Act (wk (σ Tests.g))) (x y : T 1) :
    Conv (run σ codeK ⬝ x ⬝ H σ ⬝ y ⬝ H σ) x :=
  (send (a_law data act (run σ D) x) y (H σ)).trans (d_law data act x y)

theorem s_law (data : Data σ) (act : Act (wk (σ Tests.g))) (f g x : T 1) :
    Conv (run σ codeS ⬝ f ⬝ H σ ⬝ g ⬝ H σ ⬝ x ⬝ H σ)
      (f ⬝ x ⬝ H σ ⬝ (g ⬝ x ⬝ H σ) ⬝ H σ) := by
  have p := send (a_law data act (run σ B ⬝ run σ E) f) g (H σ)
  have q := p.trans (b_law data act (run σ E) f g)
  exact (send q x (H σ)).trans (e_law data act f g x)

end FrontierResearch.Machine

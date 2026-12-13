import FrontierResearch.Head

/-! A focused formalization attempt for the repeated-context cancellation
lemma. The final theorem is kept below the elementary substitution and head
lemmas while the protection argument is developed. -/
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

/- The placeholder for the repeated function must be distinct from the x
argument. Embed a three-name context (z,f,g) into context four (z,x,f,g). -/
def embedρ : V 3 → V 4
  | none => none
  | some none => some (some none)
  | some (some none) => some (some (some none))

def embed (a : T 3) : T 4 := ren embedρ a

abbrev zv4 : V 4 := none
abbrev xv4 : V 4 := some none
abbrev fv4 : V 4 := some (some none)
abbrev gv4 : V 4 := some (some (some none))
abbrev z4 : T 4 := var zv4
abbrev x4 : T 4 := var xv4
abbrev f4 : T 4 := var fv4
abbrev g4 : T 4 := var gv4

def fill4 (a t : T 4) : T 4 :=
  sub (cons t (fun i => var (some i))) a

def fill4σ (t : T 4) : V 4 → T 4 := cons t (fun i => var (some i))

def matched (a c : T 3) : T 4 :=
  fill4 (embed a) (fill4 (embed c) (fill4 (embed a) x4))

def target : T 4 := f4 ⬝ (g4 ⬝ x4)

theorem fill4_var (t : T 4) : fill4 (var none) t = t := rfl

theorem fill4_old (i : V 3) :
    fill4 (var (some i) : T 4) t = @var 4 (some i) := rfl

theorem fill4_fill4 (a b t : T 4) :
    fill4 a (fill4 b t) = fill4 (fill4 a b) t := by
  unfold fill4
  rw [sub_sub]
  congr 1
  funext i
  cases i <;> rfl

theorem fill4_refl (a : T 4) : fill4 a z4 = a := by
  unfold fill4
  have e : cons z4 (fun i => var (some i)) =
      (fun i => var (id i) : V 4 → T 4) := by
    funext i
    cases i <;> rfl
  rw [e, sub_renaming]
  change ren id a = a
  exact ren_id _

theorem matched_sub (a c : T 3) :
    matched a c = sub (fill4σ (fill4 (embed c) (fill4 (embed a) x4)))
      (embed a) := rfl

theorem target_spine : Spine fv4 target 1 := .push .base

theorem trace_matched {a c : T 3}
    (h : Conv (matched a c) target) :
    ∃ v j k u, Path (embed a) v ∧ Spine j v k ∧
      Path (sub (fill4σ (fill4 (embed c) (fill4 (embed a) x4))) v) u ∧
      Spine fv4 u 1 := by
  obtain ⟨u, path, head⟩ := expose h target_spine
  rw [matched_sub] at path
  obtain ⟨v, j, k, source, spine, residual⟩ := trace path head
  exact ⟨v, j, k, u, source, spine, residual, head⟩

theorem ren_no_spine {n : Nat} (a : T n) (ρ : V n → V 4)
    (hρ : ∀ v, ρ v ≠ xv4) : ∀ k, ¬ Spine xv4 (ren ρ a) k := by
  induction a with
  | var v =>
    intro k
    intro h
    have e := (Spine.bare h (.refl _)).2
    exact hρ v e.symm
  | ap a b ia ib =>
    intro k
    intro h
    cases h with
    | push h => exact ia ρ hρ _ h
  | lam b ih =>
    intro k
    intro h
    cases h

theorem embed_no_x (a : T 3) :
    ∀ k, ¬ Spine xv4 (embed a) k := by
  apply ren_no_spine a embedρ
  intro v
  cases v with
  | none =>
    simp only [embedρ, xv4]
    intro h
    cases h
  | some v =>
    cases v with
    | none =>
      simp only [embedρ, xv4]
      intro h
      cases h
    | some v =>
      cases v with
      | none =>
        simp only [embedρ, xv4]
        intro h
        cases h
      | some v => exact Empty.elim v

theorem zero_head_gives_identity {a c : T 3}
    {v u : T 4} (source : Path (embed a) v)
    (spine : Spine zv4 v 0) : Path (embed a) z4 := by
  cases spine
  exact source

end FrontierResearch.Cancel

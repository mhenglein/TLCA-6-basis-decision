import FrontierResearch.Packed
import FrontierResearch.HaltRun

/-! Recover the actual eraser, then work with the equations on three
fresh names before substituting arbitrary program arguments. -/
namespace FrontierResearch.HaltFresh
open T Parallel Head Cancel Counts
open TriadRows (Row Env g e H)
open PackedSwitch (slots args)

def Normal (a : T n) := ∀ {b}, Step a b → a = b

theorem name (i : V n) : Normal (var i) := by
  intro _ p
  cases p
  rfl

theorem bind {a : T (n+1)} (h : Normal a) : Normal (lam a) := by
  intro _ p
  cases p with
  | lam p => rw [h p]

theorem stops {a b : T n} (h : Normal a) (r : Steps a b) : a = b := by
  induction r with
  | refl => rfl
  | more p _ ih =>
    cases h p
    exact ih h

theorem direct {a b : T n} (h : Normal b) (p : Conv a b) : Steps a b := by
  obtain ⟨c,u,v⟩ := common p
  cases stops h v
  exact u

theorem must_bind {a x z : T n} (path : Steps (a ⬝ x) z)
    (endShape : ∀ u v, z ≠ u ⬝ v) : ∃ t, Steps a (lam t) := by
  generalize e : a ⬝ x = w at path
  induction path generalizing a x with
  | refl => exact (endShape _ _ e.symm).elim
  | more p _ ih =>
    cases e
    cases p with
    | beta => exact ⟨_,.refl _⟩
    | ap f g =>
      obtain ⟨t,q⟩ := ih endShape rfl
      exact ⟨t,.more f q⟩

/-- This inference would be invalid for an arbitrary application as
the target. Here a non-application normal form forces a real binder. -/
theorem close_arg {f : T n} {a : T (n+1)} (h : Normal a)
    (sh : ∀ u v, a ≠ u ⬝ v) (eq : Conv (wk f ⬝ var none) a) : Conv f (lam a) := by
  obtain ⟨t,p⟩ := must_bind (direct h eq) sh
  let σ : V (n+1) → T n := cons k var
  have ee : sub σ (wk f) = f := by
    unfold wk
    erw [sub_ren]
    exact (sub_renaming f id).trans (ren_id _)
  have c := conv_substitute (steps_conv p) σ
  rw [ee,sub] at c
  have w := conv_substitute c (fun i : V n => var (n := n+1) (some i))
  erw [sub_renaming f (n := n+1) some,sub_renaming _ (n := n+1) some] at w
  have q := Conv.ap w (.refl (var (n := n+1) none))
  exact c.trans (.lam ((open_lam _).symm.trans (q.symm.trans eq)))

theorem eraser {σ : Env} (law : Force.Erases (H σ)) : Conv (σ e) K.term := by
  let term := wk (wk (σ e)) ⬝ var (n := 2) e ⬝ var g
  have probe : Conv (sub (Force.choose e) term) z := by
    have h : sub (Force.choose e) (wk (wk (σ e))) = wk (σ e) := by
      unfold wk
      erw [sub_ren,sub_ren,← sub_renaming (σ e) (n := 1) some]
      congr 1
      funext i
      exact Empty.elim i
    unfold term
    simp only [sub,h]
    exact law z (z ⬝ z)
  have eq : Conv (wk (wk (σ e) ⬝ var (n := 1) none) ⬝ var none) (var e) :=
    steps_conv (Force.one_position e term probe).steps
  have a := close_arg (name e) (by intros; intro h; cases h) eq
  exact close_arg (bind (name e)) (by intros; intro h; cases h) a

def G (σ : Env) (n : Nat) := sub (n := n) Empty.elim (σ g)

theorem closed (f : T 0) (ρ : V 3 → T n) :
    sub ρ (wk (sub (n := 2) Empty.elim f)) = sub Empty.elim f := by
  unfold wk
  erw [sub_ren,sub_sub]
  congr 1
  funext i
  exact Empty.elim i

theorem implements {σ : Env} (ek : Conv (σ e) K.term)
    (eq : Conv (PackedProbe.generic σ) PackedMachine.body.term) :
    PackedMachine.Act k (G σ n) := by
  intro a b x
  have p := conv_substitute eq (slots a b x)
  have erase := conv_substitute ek (n := n) Empty.elim
  unfold PackedProbe.generic PackedProbe.earlier at p
  simp only [wk, ren, sub] at p
  change Conv (sub (slots a b x) (wk (sub (n := 2) Empty.elim (σ g))) ⬝
    (sub (slots a b x) (wk (sub (n := 2) Empty.elim (σ g))) ⬝
      sub (slots a b x) (wk (sub (n := 2) Empty.elim (σ e))) ⬝ a) ⬝ b ⬝ x)
    (PackedMachine.program T.ap a b x) at p
  rw [closed,closed] at p
  exact (Conv.ap (.ap (.ap (.refl _) (.ap (.ap (.refl _) erase.symm)
    (.refl _))) (.refl _)) (.refl _)).trans p

end FrontierResearch.HaltFresh

import FrontierResearch.Head

/-! The fresh variable is the sole free name in context 1. -/
namespace FrontierResearch.Counts
open T Parallel Head

/-- A left inverse must apply its input to a fixed finite number of arguments.
The free variable here is the sole name in context 1. -/
theorem count (f g : T 0)
    (p : Conv (wk f ⬝ (wk g ⬝ var none)) (var none)) :
    ∃ u k, Path (wk f ⬝ var none) u ∧ Spine (n := 1) none u k := by
  let σ : V 1 → T 1 := cons (wk g ⬝ var none) Empty.elim
  have w : sub σ (wk f) = wk f := by
    unfold wk
    erw [sub_ren, ← sub_renaming f (n := 1) some]
    congr 1
    funext i
    exact Empty.elim i
  have h : Path (sub σ (wk f ⬝ var none)) (var none) := by
    rw [sub, w]
    exact expose_name p
  obtain ⟨u, j, k, steps, head, _⟩ := trace h .base
  cases j with
  | none => exact ⟨_, _, steps, head⟩
  | some i => exact Empty.elim i

/-- Test a two-parameter body by replacing its older variable by z and
its newer one by z z. Only a projection to the older variable can pass. -/
def probe : V 2 → T 1 := cons (var none ⬝ var none) (cons (var none) Empty.elim)

theorem projection (s : T 2) (p : Conv (sub probe s) (var none)) :
    Path s (var (some none)) := by
  obtain ⟨u, j, k, steps, head, rest⟩ := trace (expose_name p) .base
  cases j with
  | none =>
    have e : Spine (n := 1) none (probe none) 1 := .push .base
    have bad := ((head.substitute (σ := probe) e).bare rest).1
    rw [Nat.add_comm] at bad
    cases bad
  | some i =>
    cases i with
    | some i => exact Empty.elim i
    | none =>
      have e : Spine (n := 1) none (probe (some none)) 0 := .base
      have eq := ((head.substitute (σ := probe) e).bare rest).1
      rw [Nat.zero_add] at eq
      cases eq
      cases head
      exact steps

end FrontierResearch.Counts

import FrontierResearch.SingleGain
import FrontierResearch.SingleOdd

/-! The two last leading copies give consecutive decreases, even at J = R = 1. -/
namespace FrontierResearch.SingleLeading
open T SingleWire SingleLength SingleSeries
open SingleDepth (Has target start supply increase)
open SingleNet (Beats)
open LastBlock (basis)

abbrev family (m : Nat) := SingleMany.rule (m+2) 1 0
abbrev U (m : Nat) := u (n := 1) (family m)
abbrev D (m : Nat) := Has (family m) 0

def get (m : Nat) (c : T 1) := call (m+2) 1 (U m) (U m ⬝ c)

theorem enter (m : Nat) (c x : T 1) :
    Added (list c x (m+2)) (m+4) (get m c ⬝ x) := by
  have t := (run (m+2) 1 (U m) (U m ⬝ c) x).trans
    (act (m+2) 1 c (U m ⬝ x) (U m))
  rw [SingleMany.first,SingleMany.first] at t
  have a : Added (list c x (m+2)) 2 (U m ⬝ x ⬝ c ⬝ c) :=
    before (.push (.push (.same (.refl _)) (.refl _)) (.refl _)) (act (m+2) 1 x c c)
  rw [show m+4 = 2+m+1+1 by omega]
  exact .push (.push (SingleMany.more a _ m) (.refl _)) t

theorem known {c : T 1} (h : Old (family m) c) : Old (family m) (get m c) :=
  old_call (old_u _) (old_ap (old_u _) h)

theorem lower (h : D m (i+(m+4))) : D m i := by
  obtain ⟨b,t,v⟩ := h
  refine ⟨_,known (old_pad (m+1) t),fun x => ?_⟩
  have e := (Conv.ap (drop (m+1) b x) (.refl x)).trans (v x)
  rw [Nat.add_comm i] at e
  exact remove _ _ (SingleTail.shift e (enter _ _ _))

theorem more (h : D m (i+(m+5))) : D m i := by
  obtain ⟨b,t,v⟩ := h
  refine ⟨_,known (old_pad m t),fun x => ?_⟩
  have e := (Conv.ap (drop m b x) (.refl x)).trans (v x)
  rw [Nat.add_comm i] at e
  have a := merge (Added.push (Added.same e) (.refl _)) (enter m (pad m b) x)
  rw [Nat.add_comm 1] at a
  exact remove _ _ a

theorem two (h : D m d) (lo : 2 ≤ d) : D m 2 := by
  have up (n : Nat) (v : D m n) : D m (n+(d-2+1)) := increase h v (by omega)
  have a : SingleShift.Period (D m) (m+4) :=
    (SingleShift.both up (q := m+3) (fun _ => lower)).2
  have b : SingleShift.Period (D m) (m+5) :=
    (SingleShift.both up (q := m+4) (fun _ => more)).2
  have e := a 2
  rw [show 2+(m+4) = 1+(m+5) by omega] at e
  exact e.mp ((b 1).mpr (start _ _))

theorem enough_depth (h : D m d) (lo : 2 ≤ d) : Complete (basis (family m)) := by
  obtain ⟨p,t,v⟩ := two h lo
  apply (SingleProject.criterion (m+2) 0 0).mpr
  apply SinglePump.represent (ready t (old_k _))
  exact fun x => (run _ _ _ _ _).trans ((k_two _ _).trans (v x))

/-- For all positive J and R and all leading counts m, one exceptional
triple fails by parity. Everywhere else only a net gain is required. -/
theorem criterion (m j r : Nat) :
    let c := SingleMany.rule m (j+1) r
    Complete (basis c) ↔ (0 < m ∨ 0 < j ∨ 0 < r) ∧ Beats c (j+1) (r+1) := by
  dsimp only
  constructor
  · intro h
    refine ⟨?_,SingleNet.required h _ _ (Nat.succ_pos _)⟩
    cases m with
    | succ m => exact .inl (Nat.succ_pos _)
    | zero =>
      cases j with
      | succ j => exact .inr (.inl (Nat.succ_pos _))
      | zero =>
        cases r with
        | succ r => exact .inr (.inr (Nat.succ_pos _))
        | zero => exact False.elim (SinglePath.odd rfl h)
  rintro ⟨good,v⟩
  cases r with
  | succ r => exact (SingleGain.multi m j r).mpr v
  | zero =>
    cases j with
    | succ j => exact SinglePair.complete m j
    | zero =>
      cases m with
      | zero => exfalso; omega
      | succ m =>
        cases m with
        | zero => exact SingleOdd.complete 1 rfl
        | succ m =>
          obtain ⟨_,l,t⟩ := (SingleGain.first (m+2) 0 0).mpr v 2
          exact enough_depth (m := m) (supply t 0) l

end FrontierResearch.SingleLeading

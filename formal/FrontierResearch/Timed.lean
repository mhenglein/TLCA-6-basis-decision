import FrontierResearch.Guard

/-! The length of a weak head path. A path traced back through a
substitution cannot cost more than the original path to a free head. -/
namespace FrontierResearch
open T Head

inductive Timed : T n → T n → Nat → Prop
  | done (t) : Timed t t 0
  | next {s u t l} : Move s u → Timed u t l → Timed s t (l+1)

namespace Timed

theorem path {s t : T n} (p : Timed s t l) : Path s t := by
  induction p with
  | done => exact .refl _
  | next step _ ih => exact .more step ih

theorem measure {s t : T n} (p : Path s t) : ∃ l, Timed s t l := by
  induction p with
  | refl => exact ⟨_,.done _⟩
  | more step _ ih =>
    obtain ⟨_, q⟩ := ih
    exact ⟨_, .next step q⟩

theorem subst {s t : T m} (p : Timed s t l) (σ : V m → T n) :
    Timed (sub σ s) (sub σ t) l := by
  induction p with
  | done => exact .done _
  | next h _ ih => exact .next (h.substitute σ) ih

theorem shorter {s t u : T n} (p : Timed s t l)
    (q : Timed s u m) (h : Spine i u count) : l ≤ m := by
  induction p generalizing m with
  | done => exact Nat.zero_le _
  | next step rest ih =>
    cases q with
    | done => exact (h.stuck step).elim
    | next step' tail =>
      cases step.unique step'
      exact Nat.succ_le_succ (ih tail)

theorem back {σ : V m → T n} {s : T m} {t : T n}
    (p : Timed (sub σ s) t l) (h : Spine i t count) :
    ∃ u j r d, Timed s u d ∧ Spine j u r ∧ d ≤ l ∧ Path (sub σ u) t := by
  obtain ⟨u,j,r,a,b,c⟩ := trace p.path h
  obtain ⟨d, q⟩ := measure a
  exact ⟨u,j,r,d,q,b,(q.subst σ).shorter p h,c⟩

/-- Any path of a specialization to a variable bounds the time of
any other path on the uninstantiated expression. -/
theorem bound {σ : V m → T n} {s u : T m} {t : T n}
    (p : Timed (sub σ s) t l) (h : Spine i t count) (q : Timed s u d) : d ≤ l := by
  exact (q.subst σ).shorter p h

end Timed
end FrontierResearch

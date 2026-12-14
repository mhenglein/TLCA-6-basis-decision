import FrontierResearch.SingleExit

/-! Assemble a closed projection with gain strictly above R, then invoke the existing pump and basis compiler. -/
namespace FrontierResearch.SingleNoLead
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleLift SingleRamp SingleSchedule SingleStrip SingleExit
open SingleLine (controls send Valid)
open LastBlock (basis)

def V (s : Counts) := U s 0 ⬝ prog s
def ops (s : Counts) := copies k (pads s) ++ [U s 0,U s 0,V s]
def D (s : Counts) := line s 0 (receiver s) (g s :: ops s)

theorem valid (s : Counts) : Known s 0 (D s) := by
  apply SingleLine.known (closed s)
  intro t e
  rcases List.mem_cons.mp e with h | h
  · exact h.symm ▸ available s
  rcases List.mem_append.mp h with v | v
  · exact (List.mem_replicate.mp v).2.symm ▸ old_k _
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl|rfl
  · exact old_u _
  · exact old_u _
  · exact old_ap (old_u _) (built s)

theorem returned (s : Counts) (z : T 1) :
    All (Fix (G s (F s z))) (controls s.R (ops s)) := by
  rw [ops,SingleLine.reverse,SingleLine.repeats,controls,controls,controls,controls,
    List.nil_append]
  exact join (join (join (same (p := Fix _) (resetV s z) _) (same (p := Fix _) (resetU s z) _))
    (same (p := Fix _) (resetU s z) _)) (same (p := Fix _) (resetK s z) _)

theorem sent (s : Counts) (x : T 1) : send s.J (g s :: ops s) x = F s (Z s (Y s x)) := by
  rw [send,ops,SingleLine.forward,SingleLine.pads,send,send,send,send,← SingleLine.power_add]
  have j := s.one
  have q : s.J + s.J = (depth s+1)+1 := by unfold depth; omega
  rw [q,SingleSeries.iter_succ]
  rfl

theorem feed (s : Counts) (x : T 1) :
    Conv (D s ⬝ x) (app (G s (F s (Z s (Y s x)))) (copies (g s) s.R)) := by
  have v := supply s 0 (receiver s) x (g s :: ops s)
  rw [sent,controls,append] at v
  exact v.trans (lift ((lift (start s _) _).trans (stable (returned s _))) _)

theorem action (s : Counts) : SingleNet.Action (D s) (need s) (M s+1) := by
  apply act
  intro x t h
  exact SingleLength.before (exit s x t h) (take (feed s x) t)

theorem complete (s : Counts) : Complete (basis (row s 0)) :=
  SingleGrid.complete s 0 (valid s) (action s) (enough s)

end FrontierResearch.SingleNoLead

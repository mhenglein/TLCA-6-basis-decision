import FrontierResearch.SingleBands
import FrontierResearch.SingleFree

/-! Reduce the entire positive leading construction to a single closed appender satisfying the reset equations for its payload. -/
namespace FrontierResearch.SingleHarness
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleAccumulator SingleCycles SingleBands
open SingleLine (send controls)
open SingleFree (Y Z g)
open LastBlock (basis)

def ops (s : Spec) (l : T 1) (i : Terms) :=
  copies k (tower s l i) ++ [op s,op s] ++ i ++ [op s ⬝ l]

def D (s : Spec) (l : T 1) (t i : Terms) :=
  code s (op s) (g s t.length :: ops s l i)

def Ready (s : Spec) (l : T 1) (t : Terms) :=
  ∀ (z f : T 1), Writes f (payload s t l z) → Resets s l (op s ⬝ f)

theorem valid (s : Spec) {l : T 1} (v : ok s l) (t : Terms) {i : Terms} (q : Shape s i) :
    ok s (D s l t i) := by
  apply SingleLine.known (old_u _)
  intro x h
  rcases List.mem_cons.mp h with rfl | a
  · exact SingleFree.closed _ _
  have w : SingleLine.Valid (row s.toCounts s.m) [op s,op s] := by
    intro y g
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at g
    exact g.symm ▸ old_u _
  have u : SingleLine.Valid (row s.toCounts s.m) [op s ⬝ l] := by
    intro y g
    exact (List.mem_singleton.mp g).symm ▸ old_ap (old_u _) v
  exact validAppend (validAppend (validAppend (validCopies s _) w) (SingleCycles.valid q)) u _ a

theorem sent (s : Spec) (l x : T 1) (t i : Terms) :
    send s.J (g s t.length :: ops s l i) x =
      Tval s i l (Z s (Y s t.length (tower s l i) x)) := by
  rw [send,ops,SingleLine.forward,SingleLine.forward,SingleLine.forward,SingleLine.pads,
    send,send,send,send,send,← SingleLine.power_add]
  have j := s.one
  have q : s.J + s.J = (SingleFree.depth s+1)+1 := by unfold SingleFree.depth; omega
  rw [q,SingleSeries.iter_succ]
  rfl

theorem schedule (s : Spec) (l : T 1) (i : Terms) :
    controls s.R (ops s l i) = pack s l i ++ copies k (tower s l i*s.R) := by
  simp only [ops,SingleLine.reverse,SingleLine.repeats,controls,List.nil_append,pack,
    List.append_assoc]

theorem action (s : Spec) {l : T 1} {t i : Terms} (w : Writes l t)
    (a : Shape s i) (b : Correct s i) (v : Ready s l t) :
    SingleNet.Action (D s l t i) (SingleFree.need s (tower s l i)) (s.J*M s+1) := by
  apply act
  intro x r e
  have u := supply s.toCounts s.m (op s) x (g s t.length :: ops s l i)
  rw [sent,controls,schedule,append] at u
  have h := write s b w (Z s (Y s t.length (tower s l i) x))
  have z := u.trans (lift (resets (v _ _ h) a) _)
  exact SingleLength.before (SingleFree.exit s l x t (big s l i) h r e) (take z r)

theorem complete (s : Spec) {l : T 1} {t : Terms} (o : ok s l) (w : Writes l t)
    (v : Ready s l t) : Complete (basis (row s.toCounts s.m)) := by
  obtain ⟨i,a,b⟩ := choose s
  exact SingleGrid.complete s.toCounts s.m (valid s o t a) (action s w a b v)
    (SingleFree.enough s (big s l i))

end FrontierResearch.SingleHarness

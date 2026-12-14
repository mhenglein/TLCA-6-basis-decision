import FrontierResearch.SingleInnerChain

/-! Exact suffix thresholds for arbitrary mixtures of right combs and square chains. -/
namespace FrontierResearch.SingleInnerDecision
open T SingleWire SingleLength SingleList SingleInnerBase
open SingleShape (Block dot)
open LastBlock (basis)
variable {l f g : List Block} {q : Block} {a b : T 1} {i : Nat}
open SingleInnerPath (occurs splitAt delta)
open SingleInnerRank (rank)
open SingleInnerChain (height Chain wt heightChain)
open SingleCascade (cascade)

def score (q : Block) := max (rank q) (height q)

theorem sufficient (h : occurs score l) : Complete (basis (rule l)) := by
  obtain ⟨f,q,g,rfl,u⟩ := splitAt.mp h
  unfold score at u
  by_cases t : g.length+2 ≤ rank q
  · exact SingleInnerRank.complete f g t
  obtain ⟨m,c⟩ := SingleInnerChain.positive q (by omega)
  exact SingleInnerChain.complete c f g (by omega)

/-- A verdict on arbitrary lists. Only none leaves the case undecided. -/
def test (l : List Block) : Option Bool :=
  if occurs score l then some true else
    if occurs delta l then none else some false

theorem yes (h : test l = some true) : Complete (basis (rule l)) := by
  unfold test at h
  split at h
  · exact sufficient ‹_›
  split at h <;> contradiction

theorem no (h : test l = some false) : ¬ Complete (basis (rule l)) := by
  intro c
  have n := SingleInnerPath.necessary c
  unfold test at h
  rw [n] at h
  split at h <;> contradiction

theorem decision (h : occurs delta l → occurs score l) :
    Complete (basis (rule l)) ↔ occurs delta l :=
  ⟨SingleInnerPath.necessary,fun e => sufficient (h e)⟩

theorem exactList (h : ∀ q ∈ l, delta q ≤ 1 ∨ delta q ≤ score q) :
    Complete (basis (rule l)) ↔ occurs delta l := by
  apply decision
  intro v
  obtain ⟨f,q,g,rfl,e⟩ := splitAt.mp v
  have m := h q (by simp)
  exact splitAt.mpr ⟨f,q,g,rfl,by omega⟩

theorem chain (h : Nat) : Chain 5 h (cascade h) := by
  induction h with
  | zero => exact .nil
  | succ _ ih => exact .cons (a := dot) (b := dot) (by simp [wt]) ih

theorem cost (h : Nat) : delta (cascade h)=h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [cascade,delta,ih]

def right : Nat → Block
  | 0 => dot
  | i+1 => .fork dot (right i)

theorem rightCost (h : Nat) : delta (right h)=h ∧ rank (right h)=h := by
  induction h with
  | zero => exact ⟨rfl,rfl⟩
  | succ h ih => simp [right,delta,rank,ih.1,ih.2]

theorem lists (h : ∀ q ∈ l, (∃ i, q=cascade i) ∨ ∃ i, q=right i) :
    Complete (basis (rule l)) ↔ occurs delta l := by
  apply exactList
  intro q e
  right
  unfold score
  rcases h q e with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [cost,heightChain (chain i)];omega
  rw [(rightCost i).1,(rightCost i).2];omega

theorem inside (h : Nat) : Complete (basis (SingleInside.rule h)) ↔ 2 ≤ h := by
  have u := lists (l := [cascade h]) (by
    intro q w
    rw [List.mem_singleton] at w
    exact .inl ⟨h,w⟩)
  exact u.trans (by simp [occurs,cost])

theorem comb (h : Nat) : Complete (basis (rule [right h])) ↔ 2 ≤ h := by
  have u := lists (l := [right h]) (by
    intro q w
    rw [List.mem_singleton] at w
    exact .inr ⟨h,w⟩)
  exact u.trans (by simp [occurs,(rightCost h).1])

end FrontierResearch.SingleInnerDecision

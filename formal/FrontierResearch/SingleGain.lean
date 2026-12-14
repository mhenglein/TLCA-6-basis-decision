import FrontierResearch.SinglePump

/-! Net arity characterizations, with an unrestricted finite search.
The two-trailing-block case has a unit decrease in wrapper depth. -/
namespace FrontierResearch.SingleGain
open T SingleWire SingleLength SingleNet SinglePump
open SingleDepth (target supply)
open SingleShape (Block)
open SingleTail (Form row)
open SingleMany (rule)
open SingleSeries (pad)
open LastBlock (basis)
open TriadRows (Row)

def lastKit (f : Form) : Kit (row f) 1 (f.rest.length+1) :=
  ⟨SingleTail.call f,SingleTail.ready,SingleTail.all f⟩

def firstKit (m j r : Nat) : Kit (rule m j r) j (r+1) :=
  ⟨SingleMany.call m j r,SingleMany.ready,fun a b x =>
    before (SingleMany.operands _ _ _) (SingleMany.run m j r a b x)⟩

theorem last (f : Form) : Deep (row f) ↔ Beats (row f) 1 (f.rest.length+1) :=
  equivalence (lastKit f) (Nat.le_refl 1)

theorem first (m j r : Nat) :
    Deep (rule m (j+1) r) ↔ Beats (rule m (j+1) r) (j+1) (r+1) :=
  equivalence (firstKit m (j+1) r) (Nat.succ_pos _)

theorem rear (r : Block) :
    Complete (basis (SingleRear.rule r)) ↔
      SingleLeaf.chosen true r ∧ Beats (SingleRear.rule r) 1 1 := by
  constructor
  · exact fun h => ⟨SingleParity.necessary h,required h 1 1 (Nat.le_refl _)⟩
  rintro ⟨o,g⟩
  obtain ⟨_,l,d⟩ := (last (SingleRear.form r)).mpr g 2
  exact SingleParity.of_depth o (supply d 0) l

theorem down {c : Row} (w : Kit c 1 (r+1)) (p : Represents (basis c) (target (d+r))) :
    Represents (basis c) (target d) := by
  obtain ⟨a,o,g⟩ := supply p 0
  apply represent (w.ready (old_k _) o)
  intro x
  have e := g (k ⬝ x)
  rw [show pad (d+r) (k ⬝ x) = pad (r+1+d) x from by
    change pad (d+r) (pad 1 x) = _
    rw [← pad_add,show d+r+1 = r+1+d by omega]] at e
  exact remove _ _ (SingleTail.shift e (w.run k a x))

theorem unit {c : Row} (w : Kit c 1 2) (h : Deep c) (d : Nat) :
    Represents (basis c) (target d) := by
  suffices ∀ i, Represents (basis c) (target (d+i)) → Represents (basis c) (target d) by
    obtain ⟨u,a,b⟩ := h d
    exact this (u-d) (by rw [Nat.add_sub_of_le a]; exact b)
  intro i
  induction i with
  | zero => exact id
  | succ i ih => exact fun b => ih (down w b)

theorem pair (f : Form) (e : f.rest.length = 1) :
    Complete (basis (row f)) ↔ SingleCopy.allowed f ∧ Beats (row f) 1 2 := by
  have w := lastKit f
  rw [e] at w
  constructor
  · exact fun h => ⟨((SingleCriterion.criterion f).mp h).1,required h 1 2 (Nat.le_refl _)⟩
  rintro ⟨a,b⟩
  exact (SingleCriterion.criterion f).mpr
    ⟨a,unit w ((equivalence w (Nat.le_refl _)).mpr b) _⟩

theorem multi (m j r : Nat) :
    Complete (basis (rule m (j+1) (r+1))) ↔ Beats (rule m (j+1) (r+1)) (j+1) (r+2) := by
  constructor
  · exact fun h => required h _ _ (Nat.succ_pos _)
  intro b
  obtain ⟨d,l,t⟩ := (first m j (r+1)).mpr b (r+3)
  have v := Nat.mul_le_mul_right d (Nat.succ_pos j)
  rw [Nat.one_mul] at v
  exact SingleProject.wider (Nat.le_trans l v) t

end FrontierResearch.SingleGain

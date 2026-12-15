import FrontierResearch.SingleLinked1215Tally
import FrontierResearch.SingleGain
import FrontierResearch.SingleCycleLists

/-! Exact closed probes for the right triple, including nonempty residual
stacks. Only a zero-length residual gives a bare F. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleRightForm

variable {p q : Raw} {m n : Nat}

open SingleShape (dot)
open SingleFourWitness (sq)
open LastBlock (basis)
open SingleNet (Probe Beats)
open SingleHead renaming add → fillX
open SingleArity renaming trans → chase
open SingleYield (ap)

/-- An odd-depth leaf is present on the left. C054 therefore turns any
net saving of at least two on a closed probe into a basis. -/
theorem noSurplus : ¬Beats rule 1 1 := by
  intro h
  exact incomplete ((SingleGain.rear (.fork dot sq)).mpr ⟨rfl,h⟩)

theorem netBound (probe : Probe rule n m) : n ≤ m+1 := by
  by_cases le : n ≤ m+1
  · exact le
  exact (noSurplus ⟨n,m,probe,by omega⟩).elim

/-- A pure identity. The last contraction is R(K t) → t. -/
def idRow := U ⋄ K ⋄ (U ⋄ K ⋄ (K ⋄ K))

theorem idRowPath (t : Raw) : Path rule (idRow ⋄ t) t :=
  .more fire (.more (.left fire) (.more (.left (.left .k)) (.more .k (.more .k .done))))

def raised : Nat → Raw
  | 0 => idRow
  | d+1 => U ⋄ raised d ⋄ idRow

def residual : Nat → Raw
  | 0 => F
  | d+1 => residual d ⋄ R F

theorem raisedClosed (d : Nat) : SingleStore.closed (raised d) := by
  have h : SingleStore.closed idRow := by repeat constructor
  induction d with
  | zero => exact h
  | succ d ih => exact ⟨⟨trivial,ih⟩,h⟩

theorem raisedPath (d : Nat) : Path rule (raised d ⋄ F) (residual d) := by
  induction d with
  | zero => exact idRowPath F
  | succ d ih =>
    exact .more fire (chase (ap (idRowPath _) _) (ap ih _))

theorem residualHead (d : Nat) : Neutral (some none) (residual d) d := by
  induction d with
  | zero => exact .base
  | succ d ih => exact .arg ih

theorem withFillers (h : Path rule p q) (n : Nat) : Path rule (fillX p n) (fillX q n) := by
  induction h with
  | done => exact .done
  | more s _ ih => exact .more (SingleHead.add_step s _) ih

theorem countFillers (h : Neutral (some none) q m) (n : Nat) :
    Neutral (some none) (fillX q n) (m+n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [SingleNet.append];exact .arg ih

/-- K realizes the endpoint n=m+1. When n≤m the output has m−n
copies of R(F) followed by all n inert X's. -/
theorem exactNet : Probe rule n m ↔ n ≤ m+1 := by
  refine ⟨netBound, fun h => ?_⟩
  by_cases le : n≤m
  · refine ⟨raised (m-n),_,raisedClosed _,withFillers (raisedPath _) n,?_⟩
    have c := countFillers (residualHead (m-n)) n
    rwa [Nat.sub_add_cancel le] at c
  rw [show n=m+1 by omega]
  exact ⟨K,fillX F m,trivial,.more (SingleHead.add_step .k m) .done,
    by simpa only [Nat.zero_add] using countFillers .base m⟩


/-- The residual arguments of the beta representative may be arbitrary
lambda terms in the two-name context. Head standardization preserves
their number, but it need not preserve the residual arguments literally. -/
def betaProbe (c : TriadRows.Row) (n m : Nat) : Prop :=
  ∃ p v, SingleStore.closed p ∧ Conv (interp c (fillX (p ⋄ F) n)) v ∧
    Head.Spine (n:=2) (some none) v m

theorem betaProbeIff (c : TriadRows.Row) : betaProbe c n m ↔ Probe c n m := by
  constructor
  · rintro ⟨p,v,b,e,s⟩
    obtain ⟨_,a,h⟩ := Head.expose e s
    obtain ⟨_,t⟩ := Timed.measure a
    obtain ⟨q,w,f,_⟩ := grouped t h
    exact ⟨p,q,b,w,f⟩
  rintro ⟨p,q,b,w,f⟩
  exact ⟨p,interp c q,b,SingleVisible.eqn w,neutral_interp f c⟩

theorem exactBetaNet : betaProbe rule n m ↔ n ≤ m+1 :=
  (betaProbeIff rule).trans exactNet

theorem exactTest : SingleProbe.Test rule n ↔ n ≤ 1 := by
  change SingleProbe.Test rule n ↔ n ≤ 0 + 1
  rw [← exactNet]
  constructor
  · rintro ⟨p,g,w⟩
    exact ⟨p,F,g,w,.base⟩
  rintro ⟨p,q,g,w,f⟩
  cases f
  exact ⟨p,g,w⟩

theorem exactBetaProgram :
    (∃ p, SingleStore.closed p ∧
      Conv (interp rule (fillX (p ⋄ F) n)) (interp rule F)) ↔ n ≤ 1 := by
  rw [← exactTest]
  constructor
  · rintro ⟨p,c,h⟩
    exact ⟨p,c,SingleTrace.bare h⟩
  rintro ⟨p,c,h⟩
  exact ⟨p,c,SingleVisible.eqn h⟩

theorem exactDepth :
    Represents (basis rule) (SingleDepth.target n) ↔ n ≤ 1 :=
  (SingleProbe.exact_test rule n).trans exactTest

/-- One copy is the linked exclusion. Two or more are C083. -/
theorem allRightTriples (j : Nat) :
    ¬Complete (basis (SingleCycleLists.grow dot (j+1))) := by
  cases j with
  | zero => exact incomplete
  | succ j => exact SingleCycleLists.triples j

end FrontierResearch.SingleLinked1215

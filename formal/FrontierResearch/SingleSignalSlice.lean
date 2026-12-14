import FrontierResearch.SingleSignalLinear

/-! A partial decision on two leading blocks with an exact account on all pairs of perfect trees. -/
namespace FrontierResearch.SingleSignalSlice
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleBeaconBase

open SingleShape (Block dot)
open SingleShadowSquare (square height)
open SingleInnerPath (delta okBlock)
open SingleShadowRho (perfect found power rho one)
open SingleTwinProof (test begins negative)
open LastBlock (last basis)
open SingleSignalDecision (check)
variable {p r : Block} {b : Bool} {i h : Nat}

abbrev pair (p r : Block) := SingleTwinForm.rule [p,r]

theorem readBack (e : last p = last r) : p=r := by
  induction p generalizing r with
  | leaf i =>
    cases r with
    | leaf j =>
      match i,j with | none,none => rfl
    | fork => contradiction
  | fork x y l m =>
    cases r with
    | leaf => contradiction
    | fork a v =>
      simp only [last,Body.fork.injEq] at e
      rw [l e.1,m e.2]

theorem tall (a : perfect r) (g : 7 ≤ delta r) : Complete (basis (pair dot r)) := by
  obtain ⟨n,e⟩ := power a
  have w : r = square n := readBack e
  rw [w,height] at g
  subst r
  exact SingleBeaconTable.tall g

theorem low (a : delta p ≤ 3) (c : delta r ≤ 2) : ¬ Complete (basis (pair p r)) := by
  apply SinglePath.weight
  have a1 := okBlock p 2 (by omega)
  have b1 := okBlock r 1 (by omega)
  simp only [pair,SingleTwinForm.rule,SingleTwinForm.front,LastBlock.feed,
    SinglePath.bound,Bool.and_eq_true]
  exact ⟨⟨⟨⟨rfl,a1⟩,b1⟩,⟨rfl,rfl⟩⟩,rfl⟩

def classify (p r : Block) : Option Bool :=
  if test [p,r] then some false
  else if delta p ≤ 3 ∧ delta r ≤ 2 then some false
  else if begins p then none
  else if perfect r then if 7 ≤ delta r then some true else none
  else if check r then some true else none

theorem leaf (a : ¬ begins p) : p=dot := by
  cases p with
  | leaf i => match i with | none => rfl
  | fork => exact (a rfl).elim

theorem sound (e : classify p r = some b) : Complete (basis (pair p r)) ↔ b = true := by
  unfold classify at e
  split at e
  · rename_i a
    cases e
    exact ⟨fun h => (negative a h).elim,by intro k; contradiction⟩
  split at e
  · rename_i a
    cases e
    exact ⟨fun h => (low a.1 a.2 h).elim,by intro k; contradiction⟩
  split at e
  · contradiction
  rename_i g
  have w := leaf g
  subst p
  split at e
  · rename_i a
    split at e
    · rename_i h
      cases e
      exact ⟨fun _ => rfl,fun _ => tall a h⟩
    contradiction
  split at e
  · rename_i h
    cases e
    exact ⟨fun _ => rfl,fun _ => SingleSignalDecision.complete h⟩
  contradiction

theorem pairTest (i h : Nat) : test [square (i+1),square h] := by
  have a := one (i+1)
  have b := one h
  rw [test,Bool.and_eq_true]
  refine ⟨by rw [square];rfl,?_⟩
  simp only [SingleTwinProof.listCheck,List.length_cons,List.length_nil,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,b,trivial⟩

theorem perfectPair (i h : Nat) :
    classify (square i) (square h) =
      if i>0 ∨ h≤2 then some false else if 7≤h then some true else none := by
  cases i with
  | succ i => simp [classify,pairTest]
  | zero =>
    have a : test [square 0,square h] = false := rfl
    have b : begins (square 0) = false := rfl
    simp [classify,a,b,height,found]

theorem decided (d : i≠0 ∨ h≤2 ∨ 7≤h) :
    Complete (basis (pair (square i) (square h))) ↔ i=0 ∧ 7≤h := by
  have g := perfectPair i h
  split at g
  · rw [sound g]
    constructor
    · intro k;contradiction
    rintro ⟨_,_⟩;exfalso;omega
  split at g
  · rw [sound g]
    exact ⟨fun _ => ⟨by omega,by omega⟩,fun _ => rfl⟩
  exfalso;omega

end FrontierResearch.SingleSignalSlice

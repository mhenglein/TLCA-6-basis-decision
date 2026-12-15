import FrontierResearch.First1215LiftBody
import FrontierResearch.SingleUniform

/-! Syntactic promise and extraction of the three literal heads. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open SingleArbitrary1215 (Returns Covers)
open SingleFollow (fst snd thd)
open SinglePayload (hits)
open SingleTrace (Raw Path run)
open SingleStack (absent)

def promise (c : Row) : Prop := 2 ≤ hits fst c ∧ hits snd c = 1 ∧ hits thd c = 1

theorem countMap (i : V 3) :
    Compatible (@Body.fork 3) Nat.add (fun r j => hits i r = j) := by
  constructor
  intro a b c d h g
  rw [hits,h,g]
  rfl

theorem emptyCode (m : CL) : code Nat.add 0 0 m = 0 := by
  induction m with
  | k | s => rfl
  | ap _ _ p q => rw [code,p,q]; rfl

theorem emptyProgram (m : CL) : program Nat.add 0 0 m = 0 := by
  rw [program,test,emptyCode]
  rfl

theorem countOuter (m : CL) (b x : Nat) : expand Nat.add m 0 b x = b + x := by
  unfold expand front
  change Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add b 0) 0)
    (middle Nat.add 0 0 0 (inner Nat.add 0 0 0 (program Nat.add 0 0 m) x))) 0) 0) 0 = _
  rw [emptyProgram]
  have h : ∀ j, Nat.add 0 j = j := Nat.zero_add
  simp only [middle,repeatUse,use,pad,inner,pick,select,first,second,tag,h]
  rfl

theorem promised (m : CL) : promise (body m) := by
  refine ⟨?_,?_,?_⟩
  · rw [literal,shell]
    simp only [hits]
    have g : (if SinglePayload.focus fst (some TriadRows.e) then 1 else 0 : Nat) = 1 := rfl
    omega
  · exact ((countMap snd).expand m (A := 0) (T := 1) (X := 0) rfl rfl rfl).trans
      (countOuter m 1 0)
  · exact ((countMap thd).expand m (A := 0) (T := 0) (X := 1) rfl rfl rfl).trans
      (countOuter m 0 1)

def unitOp (_ _ : Unit) := ()

theorem absentMap : Compatible (@Body.fork 3) unitOp (fun r _ => absent r) := by
  constructor
  intro a b c d h g
  exact Bool.and_eq_true_iff.mpr ⟨h,g⟩

theorem coverMap (f : Row) : Compatible (@Body.fork 3) unitOp (fun r _ => Covers f r) :=
  ⟨fun h g => .ap h g⟩

theorem coverFree {r : Row} (f : Row) (h : absent r) : Covers f r := by
  induction r with
  | leaf i =>
    cases i with
    | none => contradiction
    | some => exact .prev _
  | fork a b u v =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
    exact .ap (u x) (v y)

abbrev kRow : Row := key Body.fork kr
abbrev gRow : Row := get Body.fork kRow kr
abbrev dRow : Row := tag Body.fork kRow 18
def pRow (m : CL) : Row := program Body.fork kRow gRow m
def lock (m : CL) : Row := protect kRow gRow dRow (pRow m)

theorem lockCovers (m : CL) : Covers (lock m) (body m) := by
  have h := coverMap (lock m)
  have mid : Covers (lock m) (front Body.fork m kr hole) :=
    h.middle (K := ()) (G := ()) (T := ()) (A := ()) (k := kRow) (g := gRow)
      (t := kr) (a := lock m) (coverFree _ rfl) (coverFree _ rfl) (.prev _) .hit
  exact .ap (.ap (.ap (.ap (.ap (.ap (.prev _) (.prev _)) (.prev _)) mid)
    (coverFree (r := instruction Body.fork kr) _ rfl)) (.prev _))
    (coverFree (r := field Body.fork kr) _ rfl)

theorem readback {m : CL} (h : Returns (body m)) :
    ∃ a t z : Raw, Path (body m) (run a t z kRow) .k ∧
      Path (body m) (run a t z gRow) .u ∧ Path (body m) (run a t z (pRow m)) .k := by
  have hp : absent (pRow m) :=
    absentMap.program (k := kRow) (g := gRow) (K := ()) (G := ()) rfl rfl m
  exact forceAll ⟨_,_,_,literal m⟩ rfl rfl rfl hp (lockCovers m) h

end FrontierResearch.First1215

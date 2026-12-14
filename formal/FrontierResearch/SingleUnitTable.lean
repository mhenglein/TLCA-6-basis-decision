import FrontierResearch.SingleUnitFrame

/-! Two finite programs. Every entry depends only on the rule and previously fixed lengths. -/
namespace FrontierResearch.SingleUnitTable
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good)
open SingleSoleBase (P)
open SingleSeries (old_pad)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (bp oldBp)
open SingleUnitFrame (Frame A Z Ypos Hpos N Q long pre)
variable {b : Frame s}

def q (s : Spec) : T 1 := pad (A s-2) k
def B (s : Spec) := bp s (q s)
def V (s : Spec) := bp s (B s)
def recvr (s : Spec) := U s ⬝ V s ⬝ U s
def start (s : Spec) : T 1 := pad (A s) k
def second (s : Spec) : T 1 := pad (Z s-1) k
def top (b : Frame s) := pad (Q b+pre b-Z s-3+(P s-1)) (recvr s)
def earlyY (b : Frame s) := pad (N b+P s-Ypos s-3) (recvr s)
def earlyH (b : Frame s) := pad (N b+P s-Hpos s-2) (recvr s)
def backB (b : Frame s) : T 1 := pad (Q b-A s-1) (U s)
def backV (b : Frame s) : T 1 := pad (Q b-A s-3) (U s)
def lateK (b : Frame s) := pad (long b-A s-7) (recvr s)
def lateU (b : Frame s) := pad (long b-Z s-3) (recvr s)
def lateH (b : Frame s) := pad (N b+long b-A s-6) (recvr s)

def yEntry (b : Frame s) (i : Nat) : T 1 :=
  if i=0 then k else if i=1 then second s else if i=Ypos s then earlyY b
  else if i=A s then backB b else if i=A s+2 then backV b
  else if i=A s+4 then lateK b else if i=Z s-1 then top b
  else if i=Z s then lateU b else start s

def hEntry (b : Frame s) (i : Nat) : T 1 :=
  if i=Hpos s then earlyH b else if i=A s+2 then lateH b else start s

def YTable (b : Frame s) (l : Terms) := ∀ i, i ≤ Z s → Hit l i (yEntry b i)
def HTable (b : Frame s) (l : Terms) := ∀ i, i ≤ Z s → Hit l i (hEntry b i)

theorem oldV (s : Spec) : Good s (V s) := oldBp (oldBp (old_pad _ (old_k _)))
theorem oldR (s : Spec) : Good s (recvr s) := old_ap (old_ap (old_u _) (oldV s)) (old_u _)

theorem goodY (b : Frame s) (i : Nat) : Good s (yEntry b i) := by
  unfold yEntry
  repeat' first | split | exact old_k _ | exact old_pad _ (old_k _) | exact old_pad _ (oldR s) | exact old_pad _ (old_u _)

theorem goodH (b : Frame s) (i : Nat) : Good s (hEntry b i) := by
  unfold hEntry
  repeat' first | split | exact old_pad _ (old_k _) | exact old_pad _ (oldR s)

theorem yMore (u : YTable b l) (t : Terms) : YTable b (l++t) :=
  fun i h => SingleSpot.right t (u i h)

theorem hMore (u : HTable b l) (t : Terms) : HTable b (l++t) :=
  fun i h => SingleSpot.right t (u i h)

end FrontierResearch.SingleUnitTable

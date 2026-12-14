import FrontierResearch.SingleZeroFrame

/-! Program the regular returns and one possible extra startup position. Slot three is free when the startup width is two. -/
namespace FrontierResearch.SingleZeroList
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good)
open SingleSeries (old_pad)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleZeroFrame (Frame W0 H I pos)
variable {b : Frame s}

def regular (b : Frame s) (i : Nat) : T 1 := pad (H b+R s-i-3) (U s)
def start (b : Frame s) : T 1 := pad b.a k
def atK (b : Frame s) : T 1 := pad (H b-b.a-6) (U s)
def ordinary (b : Frame s) : T 1 := pad (H b-I b-4) (U s)
def special (b : Frame s) : T 1 := pad (W0 b-I b+1) k
def restore (b : Frame s) : T 1 := pad (b.N-5) (U s)
def extra (b : Frame s) : T 1 := pad (W0 b+b.n-pos b-2) k

def entry (b : Frame s) (i : Nat) : T 1 :=
  if i=0 then start b
  else if i=b.a+2 then atK b
  else if i=I b then if b.n=2 then special b else ordinary b
  else if i=3 ∧ b.n=2 then restore b
  else if i=pos b ∧ 2<b.n then extra b
  else regular b i

theorem old (b : Frame s) (i : Nat) : Good s (entry b i) := by
  unfold entry
  split
  · exact old_pad _ (old_k _)
  split
  · exact old_pad _ (old_u _)
  split
  · split
    · exact old_pad _ (old_k _)
    exact old_pad _ (old_u _)
  split
  · exact old_pad _ (old_u _)
  split
  · exact old_pad _ (old_k _)
  exact old_pad _ (old_u _)

def Table (b : Frame s) (t : Terms) := ∀ i, i < b.a+5 → Hit t i (entry b i)

theorem choose (b : Frame s) :
    ∃ a l, Good s a ∧ Writes a l ∧ l.length=b.h ∧ Table b l :=
  b.can (entry b) (old b)

theorem right (h : Table b l) (t : Terms) : Table b (l++t) :=
  fun i e => SingleSpot.right _ (h i e)

theorem first (h : Table b l) : Hit l 0 (start b) := by
  have g := h 0 (by omega)
  rw [entry,if_pos rfl] at g
  exact g

end FrontierResearch.SingleZeroList

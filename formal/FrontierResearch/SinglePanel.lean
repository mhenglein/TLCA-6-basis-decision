import FrontierResearch.SingleHarness

/-! A finite cell has an explicit list of slots. Trimming it drops J slots and adds R trailing copies of K per stage. -/
namespace FrontierResearch.SinglePanel
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleDeck SingleInitial

def cell (s : Spec) (p a : T 1) := wrap s (op s ⬝ p) (op s ⬝ a)
def side (s : Spec) (p a : T 1) :=
  (copies a (s.m-1) ++ iter a (op s ⬝ p) s.J :: copies a s.R) ++ copies (op s ⬝ p) (s.R-1)
def panel (s : Spec) (p a : T 1) := args s p a ++ side s p a

theorem built (s : Spec) {p a : T 1} (h : ok s p) (u : ok s a) : ok s (cell s p a) :=
  SingleMany.old_call (old_ap (old_u _) h) (old_ap (old_u _) u)

theorem cellWrite (s : Spec) (p a : T 1) : Writes (cell s p a) (panel s p a) := by
  intro x
  have v := SingleGrid.run s.toCounts s.m (op s ⬝ p) (op s ⬝ a) x
  rw [SingleGrid.first,app] at v
  have q := SingleGrid.step s.toCounts s.m a (iter (op s ⬝ p) x s.J) (op s ⬝ p)
  rw [once a s.pos,List.cons_append,app] at q
  rw [panel,side,append,append]
  exact v.trans (lift (q.trans (lift (power s p x a) _)) _)

theorem sideLength (s : Spec) (p a : T 1) : (side s p a).length + 1 = B s := by
  have := s.pos
  have := s.two
  rw [side,List.length_append,List.length_append,List.length_cons,size,size,size,B,M]
  omega

theorem sizePanel (s : Spec) (p a : T 1) : (panel s p a).length = H s := by
  have := sideLength s p a
  rw [panel,List.length_append,widthArgs,H]
  omega

theorem top (s : Spec) (p a : T 1) : Hit (panel s p a) 0 p := by
  obtain ⟨l,h⟩ := begins s p (s.J-1)
  rw [panel,args,prefixList,h]
  exact right _ (right _ (right _ (SingleSpot.constant p s.pos)))

theorem back (s : Spec) (p a : T 1) (n : Nat) (h : n ≤ s.J*M s)
    (g : s.J*M s < n+s.R) : Hit (panel s p a) n p := by
  have v := len s p
  rw [panel,args]
  apply right
  apply left (prefixList s p) (n := (n-(prefixList s p).length-1)+1) _ (by omega)
  exact following _ (SingleSpot.constant p (by omega))

theorem sideMiddle (s : Spec) (p a : T 1) (n : Nat) (j : s.m ≤ n) (q : n < M s) :
    Hit (side s p a) n a := by
  have v := s.pos
  unfold M at q
  rw [side]
  apply right
  apply left (copies a (s.m-1)) (n := (n-s.m)+1) _ (by rw [size];omega)
  exact following _ (SingleSpot.constant a (by omega))

def trim (s : Spec) (d : Nat) (p : T 1) := code s p (copies k d)
def cropped (s : Spec) (d : Nat) (l : Terms) := l.drop (s.J*d) ++ copies k (d*s.R)

theorem oldTrim (s : Spec) (d : Nat) {p : T 1} (o : ok s p) : ok s (trim s d p) :=
  SingleLine.known o (SingleCycles.validCopies s d)

theorem crop (s : Spec) {d : Nat} {p : T 1} {l : Terms} (w : Writes p l)
    (h : s.J*d ≤ l.length) : Writes (trim s d p) (cropped s d l) := by
  intro x
  have e := supply s.toCounts s.m p x (copies k d)
  rw [SingleLine.pads,SingleLine.repeats] at e
  rw [cropped,append]
  exact e.trans (lift ((w _).trans (discard x l h)) _)

theorem cropLength (s : Spec) (d : Nat) (l : Terms) :
    (cropped s d l).length = l.length - s.J*d + d*s.R := by
  rw [cropped,List.length_append,List.length_drop,size]

theorem cropHit (s : Spec) {n m d : Nat} {x : T 1} {l : Terms} (v : Hit l n x)
    (b : s.J*d+m = n) : Hit (cropped s d l) m x := right _ (cut v b)

end FrontierResearch.SinglePanel

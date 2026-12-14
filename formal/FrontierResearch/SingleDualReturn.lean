import FrontierResearch.SingleDualSwitch

/-! The two returns read the final two or three arguments. Each passes the actual current operator to the receiver. -/
namespace FrontierResearch.SingleDualReturn
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}
open SingleDualBase
open SingleWordList (H oldH runW)
open SingleLength (Added merge before)
open SingleSeries (old_pad)
open SingleSpot (Hit Last)
variable {w : Word} {a0 : Option Word}

open SingleDualSize (Frame P N Q full offset edge far len0 len1)
variable {b : Frame s}

open SingleDualBuild (Layout)
open SingleDualTable (left right top leftC rightC second back0 back1 fixedP R0 V)
variable {d : Layout b}

open SingleDualValue
open SingleDualList (pick Ends)

open SingleDualPair (Atom Main extra longer pair)
variable {i : Bool}

open SingleDualState (headAt E State G start)

open SingleDualList (finish useLast further after)
open SingleDualSize (wide)

def suffix (d : Layout b) (x z : T 1) : Bool → Terms
  | false => [Y d x,z]
  | true => [Y d x,d.L,z]

def back (s : Spec) (i : Bool) (n : Nat) := if i then back1 s n else back0 s n
def width (b : Frame s) (i : Bool) := if i then len1 b else len0 b

theorem endE (d : Layout b) (x z : T 1) (i : Bool) :
    Ends (E d x i ++ [z]) (suffix d x z i) := by
  cases i
  · exact ⟨SL d ++ [Y d x,spell (Y d x) d.L s.w],by simp [E,suffix]⟩
  exact ⟨SL d ++ W0 d x,by simp [E,suffix]⟩

theorem zero (d : Layout b) (x z : T 1) :
    Conv (H s (pad 14 k) k ⬝ Y d x ⬝ z) (recvr d ⬝ z) := by
  obtain ⟨t,u,v⟩ := fixed b.d (pad 14 k) k
  let r := t++[k]
  have m : r.length+1=sizeH s := by
    rw [List.cons_append,List.length_cons] at u
    exact u
  have h : Hit (sy d x) 14 (pad (N b+sizeH s-17) (recvr d)) := mark d x _ (by decide)
  have w := wide b
  have g := v (Y d x)
  rw [List.cons_append] at g
  have e := SingleList.take (writesY d x (pad 14 k)) (r++[z])
  rw [append (Y d x ⬝ pad 14 k) r] at e
  refine ((Conv.ap g (.refl z)).trans (e.trans ?_))
  apply useLast (t := [z]) (SingleSpot.right _ h) (further _ (SingleDualList.ends r _))
  rw [List.length_append,List.length_append,lengthY,List.length_cons,List.length_nil]
  omega

theorem one (d : Layout b) (x z : T 1) :
    Conv (U s ⬝ pad 11 k ⬝ Y d x ⬝ d.L ⬝ z) (recvr d ⬝ z) := by
  let r := [spell (pad 11 k) d.L s.w,pad 11 k]
  have h : Hit (sy d x) 11 (pad (N b-11) (recvr d)) := mark d x _ (by decide)
  have w := wide b
  refine ((Conv.ap (fire b.d _ _ _) (.refl z)).trans
    (SingleList.take (writesY d x (pad 11 k)) (r++[z]) |>.trans ?_))
  apply useLast (t := [z]) (SingleSpot.right _ h) (further _ (SingleDualList.ends r _))
  rw [List.length_append,lengthY]
  simp only [r,List.length_append,List.length_cons,List.length_nil]
  omega

theorem returnAt (h : Ends l (suffix d x z i)) (e : l.length=n) :
    Conv (app (back s i n) l) (recvr d ⬝ z) := by
  obtain ⟨r,u⟩ := h
  have q := e
  rw [u,List.length_append] at q
  cases i
  · refine (finish (i := n-2) ⟨r,u⟩ ?_).trans (zero d x z)
    simp only [suffix,List.length_cons,List.length_nil] at q ⊢
    omega
  refine (finish (i := n-3) ⟨r,u⟩ ?_).trans (one d x z)
  simp only [suffix,List.length_cons,List.length_nil] at q ⊢
  omega

theorem land (h : Ends l (suffix d x z i)) (p : Conv y (app (back s i n) (l.drop j)))
    (v : j+3 ≤ l.length) (u : j+n=l.length) : Conv y (recvr d ⬝ z) := by
  have m : (suffix d x z i).length ≤ 3 := by cases i <;> simp [suffix]
  exact p.trans (returnAt (after h (by omega)) (by rw [List.length_drop];omega))

end FrontierResearch.SingleDualReturn

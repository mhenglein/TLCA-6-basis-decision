import FrontierResearch.SingleDualAtoms

/-! The transition changes the state by the number of Ds modulo two. At a final L the proof uses the last two operands only after supplying an input. -/
namespace FrontierResearch.SingleDualSwitch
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

open SingleDualAtoms (All stock call addL oddLast)

def advance (s : Spec) (i : Bool) := if D s%2=0 then i else !i

theorem twice (s : Spec) (i : Bool) : advance s (advance s i)=i := by
  unfold advance
  split
  · rfl
  exact Bool.not_not i

theorem join (h : All d l) (x : T 1) (i : Bool) :
    Conv (app (headAt d x i) (l++[d.L]))
      (headAt d x (if i then (l.length+1)%2==0 else l.length%2==0)) := by
  cases i
  · exact oddLast h x
  have k : All d (d.L::l) := SingleDualAtoms.both (SingleDualAtoms.one (.inl rfl)) h
  exact oddLast k x

theorem leave (h : State d x i z) (v : All d l) (j : Bool)
    (n : l.length+3=C s+j.toNat) :
    Conv (app (z ⬝ d.L) (l++[d.L]))
      (headAt d x (if j then !advance s i else advance s i)) := by
  refine (lift (SingleDualState.actL h) _).trans ((join v x i).trans ?_)
  have g := total b.d
  have e : (if i then (l.length+1)%2==0 else l.length%2==0) =
      (if j then !advance s i else advance s i) := by
    unfold advance
    cases i <;> cases j <;> simp at n ⊢ <;> apply Bool.eq_iff_iff.mpr <;> simp <;> constructor <;> intro u <;> omega
  rw [e]
  exact .refl _

theorem atL (h : State d x i z) (g : lastD s.w=false) :
    Writes (spell (V0 d) z s.w) (E d x (advance s i)) := by
  obtain ⟨w,u⟩ := endsL b.d g
  obtain ⟨l,e,v,p⟩ := stock (.D w) (d := d) (.inr rfl)
  have q := leave h v false (by rw [C,u,addL b.d,e];rfl)
  intro y
  have m : Conv (spell (V0 d) z s.w ⬝ y)
      (spell (V0 d) z (.D w) ⬝ V0 d ⬝ d.L ⬝ spell d.L y s.w ⬝ d.L) := by
    conv => lhs; rw [u]
    exact fire b.d d.L _ y
  exact m.trans ((lift ((SingleList.take (p z) [d.L]).trans q)
    [spell d.L y s.w,d.L]).trans (SingleDualState.respond d x y (advance s i)))

theorem atD (h : State d x i z) (g : lastD s.w=true) :
    Conv (spell (V0 d) z s.w) (headAt d x (!advance s i)) := by
  obtain ⟨w,u⟩ := endsD b.d g
  obtain ⟨l,e,v,p⟩ := stock w (d := d) (.inl rfl)
  have m : Conv (spell (V0 d) z s.w) (spell (V0 d) z w ⬝ d.L ⬝ pad 2 (U s) ⬝ d.L) := by
    rw [u]
    exact call (d := d) (.inr rfl) _
  let t := l++[pad 2 (U s)]
  have f : All d t := SingleDualAtoms.both v (SingleDualAtoms.one (.inr (.inr rfl)))
  have n : t.length+3=C s+1 := by
    unfold t
    rw [C,u,show load s (.D (.L w))=load s (.L w)+1 by rfl,addL b.d,List.length_append,e]
    rfl
  have q := leave h f true n
  rw [List.append_assoc] at q
  exact m.trans ((SingleList.take (p z) [pad 2 (U s),d.L]).trans q)

theorem step (h : State d x i z) : State d x (advance s i) (spell (V0 d) z s.w) := by
  unfold State
  cases g : lastD s.w
  · exact atL h g
  have q := atD h g
  cases p : advance s i
  · rw [p] at q
    exact fun y => (q.ap (.refl _)).trans (longer d x y)
  rw [p] at q
  exact q

end FrontierResearch.SingleDualSwitch

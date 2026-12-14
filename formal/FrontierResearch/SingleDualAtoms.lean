import FrontierResearch.SingleDualState

/-! Normalize the intermediate arguments supplied by V. Only two kinds of trigger occur and the resulting list uses three kinds of entries. -/
namespace FrontierResearch.SingleDualAtoms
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

def All (d : Layout b) (l : Terms) := ∀ a ∈ l, Atom d a

theorem both (p : All d l) (q : All d t) : All d (l++t) := by
  intro a h
  rcases List.mem_append.mp h with h|h
  · exact p a h
  exact q a h

theorem one (p : Atom d a) : All d [a] := by
  intro y h
  rw [List.mem_singleton.mp h]
  exact p

theorem two (d : Layout b) : All d [pad 2 (U s),d.L] :=
  both (l := [_]) (t := [_]) (one (.inr (.inr rfl))) (one (.inl rfl))

def Trigger (d : Layout b) (a : T 1) := a=d.L ∨ a=V0 d

theorem call (h : Trigger d a) (x : T 1) :
    Conv (V0 d ⬝ x ⬝ a) (x ⬝ d.L ⬝ pad 2 (U s) ⬝ d.L) := by
  have p : Conv (spell d.L a s.w) (pad 2 (U s)) := by
    rcases h with rfl|rfl
    · exact SingleDualCalls.LL d
    exact SingleDualCalls.LV d
  exact (fire b.d _ _ _).trans (.ap (.ap (.refl _) p) (.refl _))

theorem addL (c : Case s) (w : Word) : load s (.L w)=load s w+2 := by
  rw [load,load,lefts,rights,Nat.succ_mul,M2 c]
  omega

theorem stock (w : Word) (h : Trigger d a) :
    ∃ l : Terms, l.length=load s w ∧ All d l ∧ ∀ z,
      Conv (spell (V0 d) z w ⬝ a) (app (z ⬝ d.L) l) := by
  induction w generalizing a with
  | start =>
    refine ⟨_,?_,two d,call h⟩
    rw [load,lefts,rights,M2 b.d];rfl
  | L w ih =>
    obtain ⟨l,m,p,v⟩ := ih (.inl rfl)
    refine ⟨_,?_,both p (two d),fun z => ?_⟩
    · rw [List.length_append,m,addL b.d];rfl
    exact (call h _).trans (SingleList.take (v z) [pad 2 (U s),d.L])
  | D w ih =>
    obtain ⟨l,m,p,v⟩ := ih (.inr rfl)
    have u : Atom d a := h.imp_right (fun g => .inl g)
    refine ⟨_,?_,both p (one u),fun z => SingleList.take (v z) [a]⟩
    rw [List.length_append,m];rfl

theorem even {l : Terms} (h : All d l) (e : l.length%2=0) (x : T 1) :
    Conv (app (Main d x) l) (Main d x) := by
  match l with
  | [] => exact .refl _
  | [_] => contradiction
  | a::v::l =>
    have p := h a (by simp)
    have q := h v (by simp)
    have g : All d l := fun y j => h y (by simp [j])
    rw [List.length_cons,List.length_cons] at e
    exact (lift (pair p q x) l).trans (even g (by omega) x)

theorem oddLast (h : All d l) (x : T 1) :
    Conv (app (Main d x) (l++[d.L])) (headAt d x (l.length%2==0)) := by
  have v : Atom d d.L := .inl rfl
  by_cases e : l.length%2=0
  · rw [e,append];exact .ap (even h e x) (.refl _)
  rw [show l.length%2=1 by omega]
  exact even (both h (one v)) (by simp;omega) x

end FrontierResearch.SingleDualAtoms

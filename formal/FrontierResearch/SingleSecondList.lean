import FrontierResearch.SingleReply

/-! The second list supplies the two response slots. At J=1 it may be the auxiliary list, or absent in the short case. -/
namespace FrontierResearch.SingleSecondList
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SingleDeck SingleLayout SingleDesign SingleReply
open SingleBands (Short)

structure Second (s : Spec) (l : Terms) : Prop where
  nextK : ∃ a, Hit l (loc s + 1) a ∧ Conv a (SingleBackSlots.coeff s (x s))
  nextU : ∃ a, Hit l (prior s) a ∧ SingleMiddle.Useful s (y s) a

variable {s : Spec} {l t : Terms} {z : T 1}

theorem second (s : Spec) (z : T 1) : Second s (dataList s z) := by
  obtain ⟨a,h,u⟩ := (layout s).pickK
  obtain ⟨b,t,v⟩ := (layout s).pickU
  exact ⟨⟨a,inFirst s z h,u⟩,⟨b,inFirst s z t,v⟩⟩

theorem more (e : Second s l) (t : Terms) : Second s (l ++ t) := by
  obtain ⟨⟨a,h,u⟩,⟨b,q,v⟩⟩ := e
  exact ⟨⟨a,right _ h,u⟩,⟨b,right _ q,v⟩⟩

theorem repeated (s : Spec) (z : T 1) (i : Nat) (e : 1 ≤ i) :
    Second s (blocks (dataList s z) i) := by
  rw [beginBlock _ e]
  exact more (second s z) _

theorem ready (s : Spec) (f z : T 1) {r : Terms} (e : (dataList s z ++ r).length = countK s+2)
    (u : Last r f) (w : ¬ Short s → Second s r) :
    Reply s f (dataList s z ++ r) := by
  refine ⟨e,keep _ u,SingleFront.move (front s z) (fun _ _ v => right _ v),?_⟩
  intro d
  obtain ⟨⟨a,h,p⟩,⟨b,q,v⟩⟩ := w d
  exact ⟨⟨a,left _ h (by rw [SingleDesign.size,Nat.add_assoc]),p⟩,
    ⟨b,left _ q (by rw [SingleDesign.size]),v⟩⟩

def one (s : Spec) (f z : T 1) := blocks (dataList s z) s.J ++
  f :: iter f f s.J :: copies f (2*s.R-1)
def two (s : Spec) (f z : T 1) := blocks (dataList s z) (s.J+1) ++ copies f s.R
def many (s : Spec) (f z : T 1) := blocks (dataList s z) s.J ++ alt s ++ copies f s.R

theorem first (s : Spec) (f z : T 1) (e : s.m = 1) : Reply s f (one s f z) := by
  have j := s.one
  have r := s.two
  have w : (one s f z).length = countK s+2 := by
    rw [one,List.length_append,SingleList.width,SingleDesign.size,List.length_cons,List.length_cons,
      SingleList.size,countK,if_pos e]
    omega
  rw [one,beginBlock _ j,List.append_assoc] at w ⊢
  refine ready s f z w (keep _ (keepOne _ (keepOne _ (SingleSpot.many _ (by omega))))) ?_
  intro g
  have h : 1 ≤ s.J-1 := by
    by_cases t : s.J = 1
    · exact False.elim (g ⟨e,t⟩)
    · omega
  exact more (repeated s z _ h) _

theorem middle (s : Spec) (f z : T 1) (e : s.m = 2) : Reply s f (two s f z) := by
  have j := s.one
  have r := s.two
  have w : (two s f z).length = countK s+2 := by
    rw [two,List.length_append,SingleList.width,SingleDesign.size,SingleList.size,countK,
      if_neg (by omega),if_pos e]
    omega
  rw [two,SingleList.front,List.append_assoc] at w ⊢
  exact ready s f z w (keep _ (SingleSpot.many _ (by omega))) (fun _ => more (repeated s z _ j) _)

theorem rest (s : Spec) (f z : T 1) (e : 3 ≤ s.m) : Reply s f (many s f z) := by
  have j := s.one
  have r := s.two
  have w : (many s f z).length = countK s+2 := by
    rw [many,List.length_append,List.length_append,SingleList.width,SingleDesign.size,(layoutA s).width,
      SingleList.size,countK,if_neg (by omega),if_neg (by omega)]
    omega
  rw [many,beginBlock _ j,List.append_assoc,List.append_assoc] at w ⊢
  refine ready s f z w (keep _ (keep _ (SingleSpot.many _ (by omega)))) ?_
  intro _
  by_cases h : s.J = 1
  · rw [show s.J-1 = 0 by omega,blocks,List.nil_append]
    exact more ⟨(layoutA s).pickK,(layoutA s).pickU⟩ _
  · exact more (repeated s z (s.J-1) (by omega)) _

end FrontierResearch.SingleSecondList

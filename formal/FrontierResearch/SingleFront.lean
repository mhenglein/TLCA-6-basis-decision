import FrontierResearch.SinglePanel

/-! At the front of the list, place c and its required successor. Strict iteration counts also expose b at zero-based offset M. -/
namespace FrontierResearch.SingleFront
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleSpot SinglePanel SingleInitial
open SingleBands (Short)
open SingleCycles (Strict)

def alpha (s : Spec) := if s.m = 1 ∧ s.J = s.R then 1 else 0
def cutSize (s : Spec) :=
  if s.m = 1 ∧ s.J = 1 then M s else if s.J < s.R then M s-1 else 0

def Q (s : Spec) (c b : T 1) := trim s (cutSize s) (cell s c b)
def slots (s : Spec) (c b : T 1) := cropped s (cutSize s) (panel s c b)
def sizeQ (s : Spec) := H s - s.J*cutSize s + cutSize s*s.R

structure Front (s : Spec) (c b : T 1) (l : Terms) : Prop where
  at0 : Hit l 0 c
  short : Short s → Hit l 1 (b ⬝ (op s ⬝ c))
  normal : ¬ Short s → ∃ v : Terms, v.length = alpha s ∧ Hit l 1 (app c v)
  shift : Strict s → Hit l (M s) b

theorem le (s : Spec) : cutSize s ≤ M s := by
  unfold cutSize
  split
  · exact Nat.le_refl _
  · split <;> omega

theorem closed (s : Spec) {c b : T 1} (e : ok s c) (g : ok s b) : ok s (Q s c b) :=
  oldTrim s _ (built s e g)

theorem write (s : Spec) (c b : T 1) : Writes (Q s c b) (slots s c b) :=
  crop s (cellWrite _ _ _) (by rw [sizePanel,H]; exact Nat.le_trans (Nat.mul_le_mul_left _ (le s)) (Nat.le_add_right _ _))

theorem width (s : Spec) (c b : T 1) : (slots s c b).length = sizeQ s := by
  rw [slots,cropLength,sizePanel,sizeQ]

theorem spaced {s : Spec} (v : ¬ Short s) (d : s.J < s.R) :
    s.J * cutSize s + s.J = s.J * M s := by
  unfold Short at v
  rw [cutSize,if_neg v,if_pos d,← Nat.mul_succ,Nat.succ_eq_add_one]
  have := three s
  rw [Nat.sub_add_cancel (by omega)]

theorem first (s : Spec) (c b : T 1) : Hit (slots s c b) 0 c := by
  by_cases h : s.m = 1 ∧ s.J = 1
  · exact cropHit s (SinglePanel.back s c b (s.J*M s) (Nat.le_refl _) (by have := s.two;omega))
      (by rw [cutSize,if_pos h,Nat.add_zero])
  by_cases a : s.J < s.R
  · have e := spaced h a
    exact cropHit s (SinglePanel.back s c b (s.J*cutSize s) (by omega) (by omega)) rfl
  · exact cropHit s (top s c b) (by rw [cutSize,if_neg h,if_neg a,Nat.mul_zero])

theorem short {s : Spec} (c b : T 1) (h : Short s) : Hit (slots s c b) 1 (b ⬝ (op s ⬝ c)) := by
  unfold Short at h
  have u : Hit (side s c b) 0 (b ⬝ (op s ⬝ c)) := by
    rw [side,h.1,h.2]
    exact right _ (head _ _)
  exact cropHit s (left (args s c b) u (m := s.J*M s+1) (by rw [widthArgs,Nat.add_zero]))
    (by rw [cutSize,if_pos h])

theorem shift {s : Spec} (c b : T 1) (h : Strict s) : Hit (slots s c b) (M s) b := by
  obtain ⟨p,q⟩ := h
  have u := spaced (s := s) (by rintro ⟨_,g⟩;omega) q
  have a : M s = s.m+s.R := rfl
  have v := sideMiddle s c b (M s-s.J-1) (by omega) (by omega)
  apply cropHit s (n := s.J*cutSize s+M s) _ rfl
  exact left (args s c b) v (by rw [widthArgs]; omega)

theorem equal {s : Spec} (c b : T 1) (e : s.J = s.R) :
    ∃ v : Terms, v.length = alpha s ∧ Hit (panel s c b) 1 (app c v) := by
  have j := s.two
  have m := s.pos
  rw [panel,args,prefixList]
  by_cases h : s.m = 1
  · obtain ⟨l,u⟩ := second s c (s.J-2)
    rw [show s.J-2+1 = s.J-1 by omega] at u
    rw [u,h]
    have i : iter c c s.J = c ⬝ iter c c (s.J-1) := by
      have v := SingleSeries.iter_succ c c (s.J-1)
      rw [Nat.sub_add_cancel s.one] at v
      exact v
    rw [i]
    exact ⟨[iter c c (s.J-1)],by rw [alpha,if_pos ⟨h,e⟩];rfl,right _ (right _ (following _ (head _ _)))⟩
  · obtain ⟨l,u⟩ := begins s c (s.J-1)
    rw [u]
    exact ⟨[],by rw [alpha,if_neg (fun q => h q.1)];rfl,
      right _ (right _ (right _ (SingleSpot.constant c (by omega))))⟩

theorem normal {s : Spec} (c b : T 1) (h : ¬ Short s) :
    ∃ v : Terms, v.length = alpha s ∧ Hit (slots s c b) 1 (app c v) := by
  have j := s.one
  have r := s.le
  by_cases d : s.J < s.R
  · have e := spaced h d
    refine ⟨[],by rw [alpha,if_neg (by rintro ⟨_,q⟩; omega)];rfl,?_⟩
    exact cropHit s (SinglePanel.back s c b (s.J*cutSize s+1) (by omega) (by omega)) rfl
  · obtain ⟨v,p,q⟩ := equal (s := s) c b (by omega)
    unfold Short at h
    exact ⟨v,p,cropHit s q (by rw [cutSize,if_neg h,if_neg d,Nat.mul_zero])⟩

theorem ready (s : Spec) (c b : T 1) : Front s c b (slots s c b) :=
  ⟨first _ _ _,short _ _,normal _ _,shift _ _⟩

theorem move {s : Spec} {c b : T 1} {l t : Terms} (a : Front s c b l)
    (u : ∀ i x, Hit l i x → Hit t i x) : Front s c b t := by
  refine ⟨u _ _ a.at0,fun e => u _ _ (a.short e),?_,fun e => u _ _ (a.shift e)⟩
  intro e
  obtain ⟨v,g,w⟩ := a.normal e
  exact ⟨v,g,u _ _ w⟩

end FrontierResearch.SingleFront

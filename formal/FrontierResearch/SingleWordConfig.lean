import FrontierResearch.SingleWordAdjust
import FrontierResearch.SingleWordPrescribe

/-! Choose the length of the appender before specifying its selector and coefficients. All list indices here are zero-based. -/
namespace FrontierResearch.SingleWordConfig
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList

open SingleWordPhase (Setup)
open SingleWordAdjust (Tuning)
open SingleSeries (old_pad)
open SingleSpot (Hit)
open SingleLine (Valid)
variable {s : Spec}

def space (s : Spec) := M s+B s+3

structure Config (s : Spec) where
  v : Setup s
  b : Tuning v
  h : Nat
  room : space s ≤ h

def N (d : Config s) := J s*d.h+D s+B s
def skipN (d : Config s) := N d+M s
def Q (d : Config s) : T 1 := pad (skipN d+2*M s-2) k
def c (d : Config s) := U s ⬝ Q d
def z0 (d : Config s) := J s*N d+D s+R s+(if s.m = 2 then N d else width s)
def e (d : Config s) : T 1 := pad (z0 d+M s-4) (U s)
def y (d : Config s) : T 1 := pad (N d+M s-3+(2+d.b.q)) (U s)
def late (d : Config s) : T 1 := pad (d.h+M s-5) (U s)
def aux (d : Config s) : T 1 := pad (N d+width s+B s-2) (U s)
def A (d : Config s) := H s (aux d) k
def p (d : Config s) : T 1 :=
  if s.m=2 then pad (N d+M s-6) (U s) else pad (N d-M s+s.m-6) (A d)

def front (d : Config s) :=
  [c d,c d,e d] ++ copies k (M s-3) ++ [y d,p d] ++ copies k (B s-1) ++ [late d,k]

theorem M3 (d : Config s) : 3 ≤ M s := three d.v.wide
theorem B4 (d : Config s) : 4 ≤ B s := by have := M3 d;unfold B R;omega
theorem Hlow (d : Config s) : M s+B s+3 ≤ d.h := d.room
theorem Nlow (d : Config s) : d.h+B s ≤ N d := by
  have h : d.h ≤ J s*d.h := Nat.le_mul_of_pos_left _ (positive _)
  unfold N
  omega

theorem sizeF (d : Config s) : (front d).length = space s := by
  have := M3 d
  have := B4 d
  simp only [front,List.length_append,size,List.length_cons,List.length_nil,space]
  omega

theorem valid (d : Config s) : Valid (row s) (front d) := by
  have f : Good s (p d) := by
    unfold p
    split
    · exact old_pad _ (old_u _)
    exact old_pad _ (oldH (old_pad _ (old_u _)) (old_k _))
  have g (i : Nat) : Valid (row s) (copies k i) := by
    intro q b
    have h := List.eq_of_mem_replicate b
    subst q
    exact old_k _
  intro q h
  simp only [front,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (((((rfl|rfl|rfl)|u)|(rfl|rfl))|v)|(rfl|rfl))
  · exact old_ap (old_u _) (old_pad _ (old_k _))
  · exact old_ap (old_u _) (old_pad _ (old_k _))
  · exact old_pad _ (old_u _)
  · exact g _ _ u
  · exact old_pad _ (old_u _)
  · exact f
  · exact g _ _ v
  · exact old_pad _ (old_u _)
  · exact old_k _

structure Layout (d : Config s) (l : Terms) : Prop where
  length : l.length = d.h
  start : ∃ r, l = c d :: c d :: e d :: r
  atY : Hit l (M s) (y d)
  atP : Hit l (M s+1) (p d)
  atV : Hit l (M s+1+B s) (late d)

theorem layout (d : Config s) (t : Terms) (h : (front d ++ t).length=d.h) :
    Layout d (front d ++ t) := by
  have m := M3 d
  have b := B4 d
  have z : ([c d,c d,e d] ++ copies k (M s-3)).length=M s := by
    simp only [List.length_append,size,List.length_cons,List.length_nil];omega
  refine ⟨h,⟨_,rfl⟩,?_,?_,?_⟩
  · exact SingleSpot.right _ (SingleSpot.right _ (SingleSpot.right _
      (SingleSpot.left _ (SingleSpot.head _ _) (by rw [z,Nat.add_zero]))))
  · exact SingleSpot.right _ (SingleSpot.right _ (SingleSpot.right _
      (SingleSpot.left _ (SingleSpot.following _ (SingleSpot.head _ _)) (by rw [z]))))
  · exact SingleSpot.right _ (SingleSpot.left _ (SingleSpot.head _ _) (by
      rw [List.length_append,List.length_append,z,size,List.length_cons,List.length_cons,List.length_nil]
      omega))

theorem choose (v : Setup s) :
    ∃ (d : Config s), ∃ a l, Good s a ∧ Writes a l ∧ Layout d l := by
  obtain ⟨b⟩ := SingleWordAdjust.existsTuning v
  obtain ⟨i,r⟩ := SingleWordPrescribe.prescribe v (space s)
  let d : Config s := ⟨v,b,space s+i,Nat.le_add_right _ _⟩
  obtain ⟨a,t,o,q,h⟩ := r (front d) (sizeF d) (valid d)
  exact ⟨d,a,_,o,h,layout d t (by rw [List.length_append,sizeF,q])⟩

end FrontierResearch.SingleWordConfig

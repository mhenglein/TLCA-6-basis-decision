import FrontierResearch.SingleDualTable

/-! Choose lengths before assigning entries. The construction order is A, L and then the second appender. -/
namespace FrontierResearch.SingleDualBuild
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

open SingleDualTable (left right top oldL oldR oldA)

def Can (s : Spec) (n h : Nat) :=
  ∀ F : Nat → T 1, (∀ i, Good s (F i)) →
    ∃ a l, Good s a ∧ Writes a l ∧ l.length=h ∧ ∀ i, i<n → Hit l i (F i)

theorem length (d : Case s) (n : Nat) : ∃ h, n ≤ h ∧ Can s n h := by
  have v : ∃ i, ∀ l : Terms, l.length=n → SingleLine.Valid (row s) l →
      ∃ a t, Good s a ∧ t.length=i ∧ Writes a (l ++ t) := by
    rcases ends d with ⟨_,_,e⟩|⟨_,_,e⟩
    · exact SingleRackPrescribe.prescribe d.v e n
    · exact SingleRackPrescribe.untriggered d.v e n
  obtain ⟨i,h⟩ := v
  refine ⟨n+i,Nat.le_add_right _ _,?_⟩
  intro F o
  obtain ⟨l,b,k,p⟩ := SingleRackConfig.program s n F o
  obtain ⟨a,t,g,u,r⟩ := h l b k
  exact ⟨a,_,g,r,by rw [List.length_append,b,u],fun i f => SingleSpot.right _ (p i f)⟩

structure Layout (b : Frame s) where
  L : T 1
  M0 : T 1
  A : T 1
  l : Terms
  m : Terms
  a : Terms
  oldL : Good s L
  oldM : Good s M0
  writesL : Writes L l
  writesM : Writes M0 m
  writesA : Writes A a
  lenL : l.length=b.h
  lenM : m.length=b.r
  lenA : a.length=b.a
  atL : ∀ i, i<70 → Hit l i (left b i)
  atM : ∀ i, i<edge s b.h+3 → Hit m i (right b A L i)
  atA : ∀ i, i<55 → Hit a i (top b i)

theorem choose (d : Case s) : ∃ b : Frame s, Nonempty (Layout b) := by
  obtain ⟨h,i,c⟩ := length d 70
  obtain ⟨u,j,t⟩ := length d 55
  obtain ⟨r,k,g⟩ := length d (edge s h+3)
  let b : Frame s := ⟨d,h,u,r,i,j,k⟩
  obtain ⟨A,a,o,wa,la,ea⟩ := t _ (oldA b)
  obtain ⟨L,l,p,wl,ll,el⟩ := c _ (oldL b)
  obtain ⟨M,m,q,wm,lm,em⟩ := g _ (oldR b o p)
  exact ⟨b,⟨⟨L,M,A,l,m,a,p,q,wl,wm,wa,ll,lm,la,el,em,ea⟩⟩⟩

end FrontierResearch.SingleDualBuild

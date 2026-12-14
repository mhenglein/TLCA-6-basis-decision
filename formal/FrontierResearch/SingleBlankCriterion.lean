import FrontierResearch.SingleBlankCompose

/-! With no leading copy and at least two trailing copies, the four checks and a single projection are necessary and sufficient. -/
namespace FrontierResearch.SingleBlankCriterion
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleOneLoad (C)
open SingleOneTail (Route base)
open SingleSeries (list old_pad)
open SingleMany (first more operands carry)
open SingleBalance (Balanced)
open SingleHot (HasD)
open SingleTail (shift)


open SingleBlankBase (Data)
open SingleBlankReach (Safe)
open SingleShortBlock (doubleEnd test)
open SingleOneCriterion (Checks depth threshold casesD)
open SingleNet (Beats)
open SinglePump (Deep)
open LastBlock (basis)
variable {s : Spec}

theorem short (r : Nat) (w : Word) : test 1 r w → test 0 r w := by
  match w with
  | .start | .D (.D .start) | .D (.D (.L _)) | .D (.D (.D _)) => intro h;contradiction
  | .D .start => exact id
  | .L w => exact short r w
  | .D (.L w) =>
    rw [test,test,Bool.or_eq_true,Bool.or_eq_true]
    exact Or.imp_right (short r w)

theorem necessary (h : s.m=0) (u : Complete (basis (row s))) : Checks s ∧ Safe s := by
  refine ⟨⟨?_,?_,SingleWordTest.necessary u⟩,?_⟩
  · cases e : doubleEnd s.w with
    | false => rfl
    | true =>
      obtain ⟨v,t⟩ := SingleOneTail.twoD e
      unfold row at u
      rw [t] at u
      exact (SingleEnding.ending _ _ .dd u).elim
  · cases e : test 1 s.r s.w with
    | false => rfl
    | true =>
      unfold row at u
      rw [h] at u
      exact (SingleShortBlock.reject (by decide) (short _ _ e) u).elim
  intro b
  cases e : SingleHitGrammar.test s.w with
  | false => rfl
  | true =>
    have r : s.r=1 := by unfold R at b;omega
    unfold row at u
    rw [h,r] at u
    exact (SingleHitDecision.excluded e u).elim

theorem converse (h : s.m=0) (r : 2 ≤ R s) (c : Checks s) (a : Safe s)
    (u : Deep (row s)) : Complete (basis (row s)) := by
  rcases casesD s.w with ⟨i,e⟩|j
  · have k : row s = SingleMany.rule 0 (i+1) s.r := by
      cases s with
      | mk m r w =>
        change m=0 at h
        change w = _ at e
        subst m w
        exact SingleWordDecision.same _ _ _
    rw [k]
    exact (SinglePowers.classify _ _ _).mpr (by unfold R at r;omega)
  obtain ⟨d⟩ := SingleBlankBase.choose h r j c
  exact SingleBlankCompose.sufficient d a u

theorem criterion (h : s.m=0) (r : 2 ≤ R s) :
    Complete (basis (row s)) ↔ Checks s ∧ Safe s ∧ Beats (row s) (J s) (D s+R s) := by
  refine ⟨fun u => ⟨(necessary h u).1,(necessary h u).2,SingleNet.required u _ _ (positive _)⟩,?_⟩
  rintro ⟨c,a,g⟩
  obtain ⟨_,b⟩ := c.2.2
  exact converse h r c a ((SingleWordDepth.criterion (SingleBalance.sound b)).mpr g)

theorem direct (h : s.m=0) (r : 2 ≤ R s) (c : Checks s) (a : Safe s)
    (e : SingleBalance.score s.w=some (d+1)) (b : R s<d+1) : Complete (basis (row s)) :=
  converse h r c a (SingleWordDepth.direct (SingleBalance.sound e) b)

theorem projection (h : s.m=0) (r : 2 ≤ R s) :
    Complete (basis (row s)) ↔ Checks s ∧ Safe s ∧
      Represents (basis (row s)) (SingleDepth.target (depth s)) := by
  refine ⟨fun u => ⟨(necessary h u).1,(necessary h u).2,u _⟩,?_⟩
  rintro ⟨c,a,g⟩
  exact (criterion h r).mpr ⟨c,a,_,_,SingleNet.bare g,by rw [Nat.sub_zero];exact threshold s⟩

end FrontierResearch.SingleBlankCriterion

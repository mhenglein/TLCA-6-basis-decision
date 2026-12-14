import FrontierResearch.SingleSoleCriterion

/-! One trailing copy, one unit of excess and exactly one group. In this case a K stage adds one layer of padding. -/
namespace FrontierResearch.SingleUnitBase
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (Good)
open SingleSoleBase (Data P)
open SingleSoleFire (fire one)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}

structure Case (s : Spec) where
  d : Data s
  unit : d.d=0

variable (c : Case s)

def bp (s : Spec) (p : T 1) := U s ⬝ k ⬝ (U s ⬝ p)

theorem oldBp (o : Good s p) : Good s (bp s p) :=
  old_ap (old_ap (old_u _) (old_k _)) (old_ap (old_u _) o)

theorem balance (c : Case s) : SingleBalance.Balanced s.w 1 := by
  have h := c.d.balance
  rw [c.unit] at h;exact h

theorem bpAct (c : Case s) (p x : T 1) : Conv (bp s p ⬝ x) (x ⬝ p) :=
  (fire c.d k (U s ⬝ p) x).trans
    ((fire c.d p _ _).trans (.ap ((Conv.ap (padK (balance c) x) (.refl _)).trans
      (k_two _ _)) (.refl _)))

theorem basic (c : Case s) (p : T 1) : Writes (bp s p) [p] := bpAct c p

theorem countP (c : Case s) : P s=2*D s+1 := by
  have j : J s=D s+1 := weight (balance c)
  unfold P;omega

theorem three (c : Case s) : 3 ≤ P s := by
  rw [countP c];have := c.d.counts.2;omega

theorem groups (c : Case s) : SingleSoleBase.groups c.d.v=0 := by
  have h := SingleSoleBase.budget c.d
  rw [c.unit] at h;omega

theorem endL (c : Case s) (e : s.w=.L w) : c.d.v=.seed := by
  have h := groups c
  have r := e.symm.trans c.d.word
  cases j : c.d.v with
  | seed => rfl
  | one => rw [j,SingleSoleBase.groups] at h;contradiction
  | both => rw [j,SingleBlankBase.encode] at r;contradiction

theorem five (c : Case s) (e : s.w=.L w) : 5 ≤ P s := by
  have r := c.d.word
  rw [endL c e,SingleBlankBase.encode] at r
  cases h : c.d.a with
  | none => rw [h] at r;exact (c.d.hasD 0 r).elim
  | some =>
    rw [h,SingleBlankBase.start] at r
    rw [countP c,D,r,rights,rights,rights];omega

theorem minimal (c : Case s) (h : P s=3) : s.w=.D (.L .start) := by
  rcases c.d.ending with ⟨v,e⟩|⟨v,e⟩
  · have := five c e;omega
  have a : J s=D s+1 := weight (balance c)
  have t : J s=2 := by unfold P at h;omega
  have b := balance c
  rw [e] at b
  rw [J,e,lefts,lefts] at t
  cases b with
  | D g => cases g with
    | L g =>
      rcases SingleRackConfig.oneLeft g (by omega) with rfl|rfl
      · exact e
      have u := c.d.short
      rw [e] at u;contradiction

end FrontierResearch.SingleUnitBase

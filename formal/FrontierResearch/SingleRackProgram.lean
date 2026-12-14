import FrontierResearch.SingleRackExit

/-! Both control segments return, then the distinguished coefficient exits after arbitrarily many inputs. This gives the full terminal-L decision with one leading and at least two trailing copies. -/
namespace FrontierResearch.SingleRackProgram
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}

open SingleRackLayout (Layout Plan choose)
open SingleRackTuning (P End)
open SingleRackValue (marks writes value)
open SingleRackExit (g Z debt)
open SingleRackReturn (controls)
open SingleWordList (runW)
open SingleWordPayload (dataList)
open SingleWordDepth (route)
open SingleAdjacent (Back)
variable {d : Plan s} {w : Word}

def last (d : Plan s) (a : T 1) :=
  W s (U s ⬝ P d.e.b) (W s (U s ⬝ a) (U s))

def segment (s : Spec) (i : Nat) (b : T 1) := route s (W s (U s) b) (2*i+1)
def code (d : Plan s) (a : T 1) (i : Nat) :=
  W s (g d) (segment s i (segment s d.e.b.n (last d a)))

theorem old (d : Plan s) (h : Good s a) (i : Nat) : Good s (code d a i) := by
  have half {b} (h : Good s b) (i : Nat) : Good s (segment s i b) :=
    SingleWordDepth.old (allowed (old_u _) h) _
  have j : Good s (P d.e.b) := SingleSeries.old_pad _ d.e.b.valid
  exact allowed (SingleRackExit.oldG d) (half (half
    (allowed (old_ap (old_u _) j) (allowed (old_ap (old_u _) h) (old_u _))) _) _)

def lastList (d : Plan s) (a : T 1) :=
  copies (U s ⬝ a) (R s) ++ copies (U s ⬝ P d.e.b) (R s)

theorem lastBack (v : Layout d l) (h : Writes a l)
    (w : Writes f (dataList s a l z)) :
    Back (U s ⬝ f) (lastList d a) :=
  SingleAdjacent.pair (SingleRackValue.main v h w _) (SingleRackValue.main v h w _)
    (SingleRackValue.adjust v w _) _

theorem resets (v : Layout d l) (w : Writes f (dataList s a l z)) (i : Nat) :
    Back (U s ⬝ f) (controls s i) :=
  SingleRackReturn.resets (marks v a z) w i

theorem half (d : Plan s) (i : Nat) (b x : T 1) :
    Conv (segment s i b ⬝ x)
      (app (b ⬝ spell (U s) (pad ((d.e.v.d+1)*(2*i+1)) x) s.w) (controls s i)) := by
  rw [controls,append]
  exact (SingleRackCut.wrap d.e.v _ _ _).trans (lift (runW _ _ _ _) _)

theorem lastAct (d : Plan s) (a x : T 1) :
    Conv (last d a ⬝ x)
      (app (U s ⬝ spell (U s ⬝ a) (spell (U s ⬝ P d.e.b) x s.w) s.w) (lastList d a)) :=
  (runW s (U s ⬝ P d.e.b) _ x).trans (SingleList.take (runW _ _ _ _) _)

theorem begin (d : Plan s) (x : T 1) (n : Nat)
    (e : (d.e.v.d+1)*(2*i+1) = debt d n) :
    Conv (spell (U s) (pad ((d.e.v.d+1)*(2*i+1)) (spell (g d) x s.w)) s.w)
      (U s ⬝ Z d n x) := by
  rw [e]
  unfold Z SingleOneTail.term
  generalize spell (g d) x s.w = y
  generalize debt d n = j
  rw [d.e.last]
  exact .refl _

theorem ready (v : Layout d l) (h : Writes a l) (z : T 1) :
    Conv (segment s d.e.b.n (last d a) ⬝ (U s ⬝ z)) (U s ⬝ value d a z) := by
  have w := writes d h z
  let u := spell (U s) (pad ((d.e.v.d+1)*(2*d.e.b.n+1)) (U s ⬝ z)) s.w
  have g : Conv (last d a ⬝ u) (U s ⬝ value d a z) :=
    (lastAct d a u).trans (lastBack v h w)
  exact (half d _ _ _).trans ((lift g _).trans (resets v w _))

theorem act (v : Layout d l) (h : Writes a l)
    (e : (d.e.v.d+1)*(2*i+1) = debt d n) (x : T 1) :
    Conv (code d a i ⬝ x) (app (U s ⬝ value d a (Z d n x)) (copies (g d) (R s))) := by
  have u := (Conv.ap (.refl _) (begin d x n e)).trans (ready v h (Z d n x))
  have r := resets v (writes d h (Z d n x)) i
  exact (runW s _ _ x).trans (lift ((half d _ _ _).trans ((lift u _).trans r)) _)

theorem gain (v : Layout d l) (h : Writes a l) (q : 1 ≤ n)
    (e : (d.e.v.d+1)*(2*i+1) = debt d n) :
    SingleNet.Action (code d a i) n (C s+1) := by
  apply SingleList.act
  intro x t b
  subst n
  exact SingleLength.before (SingleRackExit.exit v q (writes d h (Z d t.length x)))
    (SingleList.take (act v h e x) t)

theorem arbitrary (d : Plan s) (b : Nat) :
    ∃ i n, 1 ≤ n ∧ b ≤ n ∧ (d.e.v.d+1)*(2*i+1) = debt d n := by
  let i := d.e.spent+R s+b+1
  have u : 2*i+1 ≤ (d.e.v.d+1)*(2*i+1) := Nat.le_mul_of_pos_left (2*i+1) (Nat.succ_pos d.e.v.d)
  refine ⟨i,(d.e.v.d+1)*(2*i+1)+3-d.e.spent-R s,?_,?_,?_⟩
  · unfold i at *;omega
  · unfold i at *;omega
  · unfold debt
    unfold i at *
    omega

theorem action (e : End s) (b : Nat) :
    ∃ p n, Good s p ∧ b ≤ n ∧ SingleNet.Action p n (C s+1) := by
  obtain ⟨d,a,l,h,w,k⟩ := choose e
  obtain ⟨i,n,u,g,t⟩ := arbitrary d b
  exact ⟨_,n,old d h i,g,gain k w u t⟩

theorem complete (v : Data s) (h : 2 ≤ R s) (e : s.w=.L w) :
    Complete (LastBlock.basis (row s)) := by
  obtain ⟨b⟩ := SingleRackTuning.existsEnd v h e
  obtain ⟨p,n,u,g,t⟩ := action b (C s+1+D s+R s+1)
  have q : D s+R s < J s*(n-(C s+1)) :=
    Nat.le_trans (show D s+R s+1 ≤ n-(C s+1) by omega)
      (Nat.le_mul_of_pos_left _ (positive _))
  exact SingleOneCriterion.sufficient v (SingleWordDepth.deepen v.balance u t q)

theorem decision (h : s.m=1) (r : 2 ≤ R s) (e : s.w=.L w) :
    Complete (LastBlock.basis (row s)) ↔ SingleOneCriterion.Checks s := by
  refine ⟨SingleOneCriterion.necessary h,?_⟩
  rintro ⟨x,y,d,b⟩
  rcases SingleOneCriterion.casesD s.w with ⟨i,q⟩|j
  · have t : row s = SingleMany.rule 1 (i+1) s.r := by
      cases s with
      | mk m r w =>
        change m = 1 at h
        change w = _ at q
        subst m w
        exact SingleWordDecision.same _ _ _
    rw [t]
    exact (SinglePowers.classify _ _ _).mpr (by omega)
  obtain ⟨a,z⟩ := SingleOneTail.route _ _ x y
  obtain ⟨v⟩ := SingleOneGain.choose h z j (SingleBalance.sound b)
  exact complete v r e

end FrontierResearch.SingleRackProgram

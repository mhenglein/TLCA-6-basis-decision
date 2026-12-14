import FrontierResearch.SingleWordExit
import FrontierResearch.SingleAdjacent

/-! Assemble the program in three groups of controls. Each group has even length. Every K in first position has K as its partner. -/
namespace FrontierResearch.SingleWordProgram
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList SingleWordConfig SingleWordPayload
open SingleWordPhase (phase)
open SingleWordAdjust (P)
open SingleWordExit (g Z debt)
open SingleWordDepth (route)
open SingleAdjacent (Reset Back)
variable {s : Spec} {d : Config s} {a z f : T 1} {l : Terms}

def last (d : Config s) (a : T 1) :=
  W s (U s ⬝ P d.b) (W s (U s ⬝ a) (U s))

def segment (s : Spec) (i : Nat) (b : T 1) := route s (W s (U s) b) (2*i+1)
def code (d : Config s) (a : T 1) (i : Nat) :=
  W s (g d) (segment s i (segment s d.b.n (last d a)))

theorem old (d : Config s) (h : Good s a) (i : Nat) : Good s (code d a i) := by
  have half {b} (h : Good s b) (i : Nat) : Good s (segment s i b) :=
    SingleWordDepth.old (allowed (old_u _) h) _
  have j : Good s (P d.b) := SingleSeries.old_pad _ d.b.valid
  exact allowed (SingleWordExit.oldG d) (half (half
    (allowed (old_ap (old_u _) j) (allowed (old_ap (old_u _) h) (old_u _))) _) _)

def lastList (d : Config s) (a : T 1) :=
  copies (U s ⬝ a) (R s) ++ copies (U s ⬝ P d.b) (R s)
def controls (s : Spec) (i : Nat) :=
  copies (U s) (R s) ++ copies k ((2*i+1)*R s)

theorem lastBack (v : Layout d l) (h : Writes a l)
    (w : Writes f (dataList s a l z)) :
    Back (U s ⬝ f) (lastList d a) :=
  SingleAdjacent.pair (SingleWordSelector.main v h w _) (SingleWordSelector.main v h w _)
    (SingleWordSelector.adjust v w _) _

theorem resets (v : Layout d l) (w : Writes f (dataList s a l z)) (i : Nat) :
    Back (U s ⬝ f) (controls s i) := by
  have j : ∀ x, Reset (U s ⬝ f) (U s) x := SingleWordReturn.bare v w
  have u : Reset (U s ⬝ f) k k := SingleWordReturn.kk v w
  apply SingleAdjacent.test (SingleAdjacent.constant _ (j _) (SingleAdjacent.any j _)
    (SingleAdjacent.endSame _ u))
  rw [SingleAdjacent.Even,List.length_append,size,size,Nat.succ_mul (2*i),Nat.mul_assoc]
  omega

theorem half (d : Config s) (i : Nat) (b x : T 1) :
    Conv (segment s i b ⬝ x)
      (app (b ⬝ spell (U s) (pad ((d.v.d+1)*(2*i+1)) x) s.w) (controls s i)) := by
  rw [controls,append]
  exact (SingleWordCut.wrap d.v _ _ _).trans (lift (runW _ _ _ _) _)

theorem lastAct (d : Config s) (a x : T 1) :
    Conv (last d a ⬝ x)
      (app (U s ⬝ spell (U s ⬝ a) (spell (U s ⬝ P d.b) x s.w) s.w) (lastList d a)) :=
  (runW s (U s ⬝ P d.b) _ x).trans (SingleList.take (runW _ _ _ _) _)

theorem begin (d : Config s) (x : T 1) (n : Nat)
    (e : (d.v.d+1)*(2*i+1) = d.v.t+debt d n) :
    Conv (spell (U s) (pad ((d.v.d+1)*(2*i+1)) (spell (g d) x s.w)) s.w)
      (U s ⬝ Z d n x) := by
  have last (p : T 1) : spell (U s) p s.w =
      iter (U s) (SingleWordStock.sigma s d.v.w p) (d.v.j+1) := by
    rw [d.v.ends,SingleWordLoad.final]
  rw [last,e,SingleLength.pad_add]
  have t := SingleTail.finish (d.v.sigma_adds (pad d.v.t (pad (debt d n) (spell (g d) x s.w))))
  have left {p q : T 1} (w : Conv p q) (j : Nat) : Conv (iter (U s) p j) (iter (U s) q j) := by
    induction j with
    | zero => exact w
    | succ _ ih => exact .ap (.refl _) ih
  exact left t _

theorem ready (v : Layout d l) (h : Writes a l) (z : T 1) :
    Conv (segment s d.b.n (last d a) ⬝ (U s ⬝ z)) (U s ⬝ value d a z) := by
  have w := writes d h z
  let u := spell (U s) (pad ((d.v.d+1)*(2*d.b.n+1)) (U s ⬝ z)) s.w
  have g : Conv (last d a ⬝ u) (U s ⬝ value d a z) :=
    (lastAct d a u).trans (lastBack v h w)
  exact (half d _ _ _).trans ((lift g _).trans (resets v w _))

theorem act (v : Layout d l) (h : Writes a l)
    (e : (d.v.d+1)*(2*i+1) = d.v.t+debt d n) (x : T 1) :
    Conv (code d a i ⬝ x) (app (U s ⬝ value d a (Z d n x)) (copies (g d) (R s))) := by
  have u := (Conv.ap (.refl _) (begin d x n e)).trans (ready v h (Z d n x))
  have r := resets v (writes d h (Z d n x)) i
  exact (runW s _ _ x).trans (lift ((half d _ _ _).trans ((lift u _).trans r)) _)

theorem gain (v : Layout d l) (h : Writes a l) (q : 1 ≤ n)
    (e : (d.v.d+1)*(2*i+1) = d.v.t+debt d n) :
    SingleNet.Action (code d a i) n (C s) := by
  apply SingleList.act
  intro x t b
  subst n
  exact SingleLength.before (SingleWordExit.exit v q (writes d h (Z d t.length x)))
    (SingleList.take (act v h e x) t)

theorem arbitrary (d : Config s) (b : Nat) :
    ∃ i n, 1 ≤ n ∧ b ≤ n ∧ (d.v.d+1)*(2*i+1) = d.v.t+debt d n := by
  let i := d.v.t+SingleWordExit.spent d+R s+b+1
  have u : 2*i+1 ≤ (d.v.d+1)*(2*i+1) := Nat.le_mul_of_pos_left (2*i+1) (Nat.succ_pos d.v.d)
  refine ⟨i,(d.v.d+1)*(2*i+1)+3-d.v.t-SingleWordExit.spent d-R s,?_,?_,?_⟩
  · unfold i at *;omega
  · unfold i at *;omega
  · unfold debt
    unfold i at *
    omega

theorem action (v : SingleWordPhase.Setup s) (b : Nat) :
    ∃ p n, Good s p ∧ b ≤ n ∧ SingleNet.Action p n (C s) := by
  obtain ⟨d,a,l,h,w,k⟩ := choose v
  obtain ⟨i,n,u,g,t⟩ := arbitrary d b
  exact ⟨_,n,old d h i,g,gain k w u t⟩

theorem complete (v : SingleWordPhase.Setup s) : Complete (LastBlock.basis (row s)) := by
  obtain ⟨p,n,u,g,t⟩ := action v (C s+D s+R s+1)
  have q : D s+R s < J s*(n-C s) :=
    Nat.le_trans (show D s+R s+1 ≤ n-C s by omega)
      (Nat.le_mul_of_pos_left _ (positive _))
  exact SingleWordOpen.sufficient v.wide v.ends v.balance
    (SingleWordDepth.deepen v.balance u t q)

theorem multiple (h : 2 ≤ s.m) (e : s.w = SingleWordLoad.finish w (j+1))
    (r : SingleBalance.score s.w = some (b+1)) : Complete (LastBlock.basis (row s)) := by
  obtain ⟨t,g⟩ := SingleWordStock.appends h w 1
  exact complete (s := s) ⟨w,j,b,t,h,e,SingleBalance.sound r,g⟩

end FrontierResearch.SingleWordProgram

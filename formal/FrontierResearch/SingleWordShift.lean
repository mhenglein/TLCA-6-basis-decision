import FrontierResearch.SingleWordLoad
import FrontierResearch.SingleWordDepth

/-! An appender seed and two consecutive upward shifts. The generating action on the word prefix through DD is needed without any extra argument. -/
namespace FrontierResearch.SingleWordShift
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U B powers bare sigma appends)
open SingleWordLoad (load prefixTwo finish final)
open SingleShift (Period both)
open SinglePump (Deep)
open SingleBalance (Balanced)
open SingleTail (shift)
variable {s : Spec} {w : Word}

def Reach (s : Spec) (n i : Nat) := ∃ a : T (n+1), Old (row s) a ∧ Increases a i

theorem seed (h : 2 ≤ s.m) (n : Nat) : ∃ i, Reach s n i := by
  let a := U s (n := n+1) ⬝ k
  have o : Old (row s) a := old_ap (old_u _) (old_k _)
  refine ⟨load s s.w+1+1+(SingleWordStock.N s+s.r),_,allowed o o,fun x => ?_⟩
  obtain ⟨y,v⟩ := strip (show Added _ (s.r+1) _ from give s a a x)
  have t := merge (SingleWordStock.pair h k _ y) v
  exact merge (Added.push (SingleWordLoad.stock h s.w x k k) (.refl _)) t

def grow (s : Spec) (p a : T n) := W s (U s) (W s (U s ⬝ p) a)

theorem extendTwo (h : 2 ≤ s.m) {a : T n} (v : Increases a i) (x p : T n) :
    let y := spell (U s) x s.w
    Added (y ⬝ p ⬝ p) (load s s.w-1+(i+R s+R s-1)) (grow s p a ⬝ x) := by
  let y := spell (U s) x s.w
  have e := merge (give s (U s ⬝ p) a y) (give s (U s) (W s (U s ⬝ p) a) x)
  have j := merge (v _) e
  rw [show i+(R s+R s) = i+R s+R s-1+1 by unfold R;omega] at j
  obtain ⟨z,t⟩ := strip j
  exact merge (prefixTwo h _ _ _ z) t

theorem step (h : 2 ≤ s.m) (e : s.w = finish w (j+1)) (n : Nat) :
    ∃ b, (∀ i, Reach s n i → Reach s n (i+(b+1))) ∧
      (∀ i, Reach s n i → Reach s n (i+(b+2))) := by
  obtain ⟨t,v⟩ := appends h w (n+1)
  let b := t+B s*(j+1)+(load s s.w-1)+(R s+R s-1)
  have ord (j : Nat) : Old (row s) (iter (U s) (U s) j : T (n+1)) := by
    induction j with
    | zero => exact old_u _
    | succ j ih => exact old_ap (old_u _) ih
  have r : 1 ≤ R s := Nat.succ_pos _
  refine ⟨b,?_,?_⟩
  · rintro i ⟨a,o,f⟩
    refine ⟨_,allowed (old_u _) (allowed (old_ap (old_u _) (old_u _)) o),fun x => ?_⟩
    have g := extendTwo h f x (U s)
    dsimp only at g
    have m : spell (U s) x s.w = iter (U s) (sigma s w x) (j+1) := by rw [e,final]
    rw [m] at g
    rw [show i+(b+1) = t+(1+B s*(j+1))+(load s s.w-1+(i+R s+R s-1)) by unfold b;omega]
    exact merge (merge (v _) (bare h _ _)) g
  · rintro i ⟨a,o,f⟩
    refine ⟨_,allowed (old_u _) (allowed (old_ap (old_u _) (ord (j+1))) o),fun x => ?_⟩
    have g := extendTwo h f x (iter (U s) (U s) (j+1))
    dsimp only at g
    have m : spell (U s) x s.w = iter (U s) (sigma s w x) (j+1) := by rw [e,final]
    rw [m] at g
    rw [show i+(b+2) = t+(2+B s*(j+1))+(load s s.w-1+(i+R s+R s-1)) by unfold b;omega]
    exact merge (merge (v _) (powers h _ _ _)) g

theorem high (h : Balanced s.w d) (u : Deep (row s)) (n b : Nat) :
    ∃ a : T (n+1), Old (row s) a ∧ ∃ i, ∀ x, Conv (spell a x s.w) (pad (R s+b+i) x) := by
  obtain ⟨v,e,t⟩ := u (R s+b+1)
  cases v with
  | zero => exfalso; omega
  | succ v =>
    obtain ⟨a,o,f⟩ := SingleDepth.supply t n
    have g := Nat.le_mul_of_pos_left v (positive s.w)
    refine ⟨a,o,lefts s.w*v+d-(R s+b),fun x => ?_⟩
    rw [show R s+b+(lefts s.w*v+d-(R s+b)) = lefts s.w*v+d by omega]
    exact padded h f x

theorem down (h : Balanced s.w d) (u : Deep (row s)) (n : Nat) :
    ∃ j, ∀ i, Reach s n (i+(j+1)) → Reach s n i := by
  obtain ⟨a,o,j,t⟩ := high h u n 1
  refine ⟨j,fun i r => ?_⟩
  obtain ⟨b,q,v⟩ := r
  refine ⟨_,allowed o q,fun x => ?_⟩
  have g := merge (v (pad (R s+1+j) x)) (shift (Conv.ap (.refl _) (t x)) (give s a b x))
  rw [show i+(j+1)+R s = R s+1+j+i by omega] at g
  exact cancel _ _ g

theorem every (h : 2 ≤ s.m) (e : s.w = finish w (j+1)) (g : Balanced s.w d)
    (u : Deep (row s)) (n i : Nat) : Reach s n i := by
  obtain ⟨a,v,t⟩ := step h e n
  obtain ⟨b,p⟩ := down g u n
  have f := (both v p).1
  have q := (both t p).1
  have r : Period (Reach s n) 1 := by
    intro i
    have x := f (i+1)
    rw [show i+1+(a+1) = i+(a+2) by omega] at x
    exact x.symm.trans (q i)
  have z (m : Nat) : Reach s n m ↔ Reach s n 0 := by
    induction m with
    | zero => exact Iff.rfl
    | succ m ih => exact (r m).trans ih
  obtain ⟨m,w⟩ := seed h n
  exact (z i).mpr ((z m).mp w)

theorem depths (h : 2 ≤ s.m) (e : s.w = finish w (j+1)) (g : Balanced s.w d)
    (u : Deep (row s)) (b : Nat) : Represents (LastBlock.basis (row s)) (SingleDepth.target b) := by
  obtain ⟨a,o,i,t⟩ := high g u 0 b
  obtain ⟨p,v,r⟩ := every h e g u 0 i
  apply SinglePump.represent (ready o v)
  intro x
  have z := merge (r (pad (R s+b+i) x)) (shift (Conv.ap (.refl _) (t x)) (give s a p x))
  rw [show R s+b+i = i+R s+b by omega] at z
  exact remove _ _ z

end FrontierResearch.SingleWordShift

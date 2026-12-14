import FrontierResearch.SingleSolePair

/-! Use the same stage count to select either copy at a pair of L letters. Extra triggers allow the pair to be at the very end. -/
namespace FrontierResearch.SingleSoleShift
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers)
open SingleSeries (old_pad)
open SingleTail (shift)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleSoleBase (Data)
open SingleSoleFire (fire)
variable {F G : T (n+1) → T (n+1)}
open SingleSoleStages (Can chain change)
open SingleSolePut (put)
open SingleSolePair (Twin)
open SingleWordShift (Reach)

def delta (s : Spec) (i : Nat) (x : T n) :=
  spell (U s ⬝ x) (pad i k) s.w ⬝ k ⬝ k ⬝ k

theorem compile (c : Data s) (n : Nat) : ∃ l, ∀ i, Can (n := n) s (delta s i) l := by
  obtain ⟨m,p⟩ := put c n
  obtain ⟨b,f⟩ := SingleSoleApply.use c n
  have a : Can (n := n) s (fun x => U s ⬝ x) b := f (old_u _)
  have e : Can (n := n) s (fun x => x ⬝ k) m := p (old_k _)
  refine ⟨b+b+m+m+m+m+m,fun i => ?_⟩
  have r : Can (n := n) s (fun x => x ⬝ pad i k) m := p (old_pad _ (old_k _))
  apply change (chain (chain (chain (chain (chain (chain a a) e) r) e) e) e)
  intro x
  exact Conv.ap (.ap (.ap ((fire c (U s ⬝ x) k (pad i k)).trans (k_two _ _))
    (.refl _)) (.refl _)) (.refl _)

theorem bigger (t : Twin (n := n) s s.w i j) (x : T n) :
    Added x (j+2) (delta s i x) := by
  obtain ⟨_,h,r⟩ := t x (pad i k) k
  have q := (Conv.ap (.ap (SingleTail.finish h) (.refl x)) (.refl x)).trans (k_two _ _)
  exact .push (.push (shift q r) (.refl _)) (.refl _)

theorem smaller (t : Twin (n := n) s s.w i j) (x : T n) :
    Added x (j+1) (delta s (i+1) x) := by
  obtain ⟨_,h,r⟩ := t x (pad (i+1) k) k
  have q := Conv.ap (SingleTail.finish (.push h (a := x) (.refl _))) (.refl x)
  have e := Added.push (shift q r) (a := k) (.refl _)
  obtain ⟨z,l⟩ := strip e
  exact .push (shift (k_two x z) l) (.refl _)

theorem up (a : Can s F l) (b : ∀ x, Added x j (F x)) :
    ∀ i, Reach s n i → Reach s n (i+(l+j)) := by
  rintro i ⟨p,o,v⟩
  obtain ⟨u,h,r⟩ := a o
  refine ⟨u,h,fun x => ?_⟩
  rw [show i+(l+j)=j+(i+l) by omega]
  exact merge (b x) (merge (v _) (r _))

theorem reach (c : Data s) (d : SinglePump.Deep (row s)) (n : Nat) :
    ∀ i, Reach s n i := by
  obtain ⟨i,j,t⟩ := SingleSolePair.twins c (n+1) (SingleSolePair.has c)
  obtain ⟨l,v⟩ := compile c n
  have a := up (v (i+1)) (smaller t)
  have b := up (v i) (bigger t)
  rw [← Nat.add_assoc l j 1] at a
  rw [← Nat.add_assoc l j 2] at b
  exact SingleOneDepth.consecutive (l+j) a b (SingleWordShift.down c.balance d n)
    ⟨_,SingleSolePut.oldSeed s,SingleSoleFire.seed c⟩

end FrontierResearch.SingleSoleShift

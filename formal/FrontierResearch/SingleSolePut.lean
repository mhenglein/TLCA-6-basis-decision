import FrontierResearch.SingleSoleCorrect

/-! Append any older term by a fixed number of stages, independent of that term. The last D itself supplies a trigger. -/
namespace FrontierResearch.SingleSolePut
open T SingleWire SingleLength SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers)
open SingleBlankTrigger (cost)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleSoleBase (Data P)
open SingleSoleFire (fire basic)
variable {F G : T (n+1) → T (n+1)}
open SingleSoleStages (Can stage chain change)
open SingleSoleCorrect (correct)

def seed (s : Spec) : T n := U s ⬝ (U s ⬝ k) ⬝ (U s ⬝ k)
def attach (s : Spec) (p : T n) := U s ⬝ seed s ⬝ (U s ⬝ p)
def h (s : Spec) := J s*(P s+2)+D s+1

theorem spellUp (g : Increases a i) (x : T n) (w : Word) :
    Added x (lefts w*i+rights w) (spell a x w) := by
  induction w with
  | start => rw [lefts,rights,Nat.one_mul];exact g _
  | L w ih =>
    rw [lefts,rights,Nat.succ_mul,Nat.add_right_comm]
    exact merge ih (g _)
  | D w ih => exact .push ih (.refl _)

theorem attachLast (c : Data s) (p x : T n) :
    ∃ y, Added x (h s) y ∧ Conv (attach s p ⬝ x) (y ⬝ p) :=
  ⟨_,.push (spellUp (SingleSoleFire.seed c) x s.w) (.refl _),
    (fire c (seed s) (U s ⬝ p) x).trans (fire c p _ _)⟩

theorem attaches (c : Data s) (p : T n) : Increases (attach s p) (h s+1) := by
  intro x
  obtain ⟨_,u,v⟩ := attachLast c p x
  exact .push u v

theorem oldSeed (s : Spec) : Old (row s) (seed s : T (n+1)) :=
  old_ap (old_ap (old_u _) (old_ap (old_u _) (old_k _))) (old_ap (old_u _) (old_k _))

theorem oldAttach {p : T (n+1)} (o : Old (row s) p) : Old (row s) (attach s p) :=
  old_ap (old_ap (old_u _) (oldSeed s)) (old_ap (old_u _) o)

def Put (s : Spec) (n l : Nat) :=
  ∀ {a : T (n+1)}, Old (row s) a → Can s (fun x => x ⬝ a) l

theorem put (c : Data s) (n : Nat) : ∃ l, Put s n l := by
  rcases c.ending with ⟨w,e⟩|⟨w,e⟩
  · obtain ⟨F,l,u,g⟩ := correct c n (lefts w*(h s+1)+rights w+h s)
    refine ⟨l+1,fun {a} o => change (chain u (stage c (oldAttach o))) ?_⟩
    intro x
    rw [e]
    obtain ⟨_,r,v⟩ := attachLast c a (spell (attach s a) (F x) w)
    exact v.trans (.ap (g (merge (spellUp (attaches c a) (F x) w) r)) (.refl _))
  obtain ⟨F,l,u,g⟩ := correct c n (cost w 1+1)
  refine ⟨l+1,fun {a} o => change (chain u (stage c (old_ap (old_u _) o))) ?_⟩
  intro x
  rw [e]
  have r := SingleBlankTrigger.trigger (basic c a) w (F x) (spell a (U s ⬝ a) s.w)
  exact (fire c a _ _).trans (.ap (g r) (.refl _))

end FrontierResearch.SingleSolePut

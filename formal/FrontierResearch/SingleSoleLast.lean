import FrontierResearch.SingleSoleFire

/-! For a group L (LD)* the last slot on two inputs is the child below that group. -/
namespace FrontierResearch.SingleSoleLast
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers B eval rank)
open SingleSeries (old_pad)
open SingleTail (shift)
open SingleBlankTrigger (Acts cost)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleSoleBase (Data groups)
open SingleSoleFire (one fire single pass)
open SingleBlankChoice (forward oldForward)
open SingleZeroMark (child)

def under (s : Spec) (v : Layers) (x : T n) :=
  match child v with
  | none => x
  | some v => eval s x v

def Last (a b : T n) (q : Nat) := ∀ y z, ∃ u, Added y q u ∧ Conv (a ⬝ y ⬝ z) (u ⬝ b)

def width (s : Spec) : Layers → Nat
  | .seed | .one _ => 1
  | .both v => cost s.w (width s v)+ (rank s+width s v)

theorem positive (s : Spec) (v : Layers) : 1 ≤ width s v := by
  cases v with
  | seed | one => exact Nat.le_refl _
  | both => have := (SingleBlankTrigger.range s).1;rw [width];omega

theorem basicLast (c : Data s) (p : T n) : Last (U s ⬝ p) p 1 :=
  fun _ _ => ⟨_,.push (.same (.refl _)) (.refl _),fire c _ _ _⟩

theorem step (c : Data s) (e : Last a f q) :
    Last (B s a) f (cost s.w q+(rank s+q)) := by
  intro y z
  let u := spell a y s.w
  have h : Acts a q := by
    intro p x
    obtain ⟨_,b,t⟩ := e p x
    exact .push b t
  obtain ⟨v,b,g⟩ := e (spell u z s.w) u
  have d := merge (single c u z) b
  have m := (SingleBlankTrigger.range s).1
  refine ⟨v,SingleBlankTrigger.send h d (by omega),?_⟩
  exact (Conv.ap (fire c a (U s) y) (.refl z)).trans ((fire c u a z).trans g)

theorem last (c : Data s) (v : Layers) (x : T n) :
    Last (eval s x v) (under s v x) (width s v) := by
  induction v with
  | seed | one => exact basicLast c _
  | both v ih => exact step c ih

theorem choose (c : Data s) (v : Layers) (x p z : T n) :
    Conv (eval s x v ⬝ pad (width s v) p ⬝ z) (p ⬝ under s v x) := by
  obtain ⟨_,b,h⟩ := last c v x (pad (width s v) p) z
  exact h.trans (.ap (SingleTail.finish b) (.refl _))

def head (s : Spec) (p : T n) : Layers → T n
  | .seed => p
  | .one v => forward s (pad (width s v) (head s p v))
  | .both v => head s p v

def sel (s : Spec) (p : T n) (v : Layers) := pad (width s v) (head s p v)

theorem old {p : T (n+1)} (o : Old (row s) p) (v : Layers) :
    Old (row s) (sel s p v) := by
  apply old_pad
  induction v with
  | seed => exact o
  | one v ih => exact oldForward (old_pad _ ih)
  | both v ih => exact ih

theorem peel (c : Data s) (v : Layers) (p x : T n) :
    ∀ {y}, Added (head s p v ⬝ under s v x) (groups v) y → Conv y (p ⬝ x) := by
  induction v with
  | seed => exact fun b => zero b
  | both _ ih => exact ih
  | one v ih =>
    intro y b
    obtain ⟨z,u⟩ := strip b
    exact ih (shift ((pass c (sel s p v) (eval s x v) z).trans (choose c _ _ _ _)) u)

theorem applySel (c : Data s) (v : Layers) (p x : T n)
    (h : Added (eval s x v ⬝ sel s p v) (groups v+1) y) : Conv y (p ⬝ x) := by
  obtain ⟨z,u⟩ := strip h
  exact peel c v p x (shift (choose c v x (head s p v) z) u)

end FrontierResearch.SingleSoleLast

import FrontierResearch.SingleBeaconPlain

/-! The only two tests of the leading block needed for dispatch. -/
namespace FrontierResearch.SingleBeaconGate
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleMachine (Eqv arg pure)
open SingleOrbitBase (eval read step plug left strip applyK)
open SingleStaged (pad)
open SingleShadowSquare (square)
open SingleShape (Block dot)
local notation "K" => Raw.k
local notation "U" => Raw.u
open SingleBeaconBase

open SingleBeaconList
variable {r : Block} {p q x y z v w : Raw} {i j n m h s t : Nat} {xs : List Raw}
open SingleBeaconPlain

theorem elevenK (r : Block) (h : Nat) (a : E r x (pad m K)) (b : m=n+11) :
    E r (J h ⋄ x) (pad n K) := by
  obtain ⟨l,c,f⟩ := eleven r (pad (dist h+21) K) x
  subst m
  exact c.trans (spend (strip a _) l (by omega))

theorem selfJ (r : Block) (h : Nat) :
    E r (J h ⋄ J h) (pad (dist h) K) := by
  obtain ⟨l,c,f⟩ := eleven r (pad (dist h+21) K) (J h)
  exact c.trans (spend (elevenK r h (m := dist h+21) (n := dist h+10)
    (.refl _) (by omega)) l (by omega))

theorem loadK (r : Block) (h : Nat) (a : E r x (pad m K)) (b : m=n+27) :
    E r (R h ⋄ x) (pad n K) := by
  obtain ⟨l,c,f⟩ := twentySeven r h x
  subst m
  exact c.trans (spend (strip (strip a _) _) _ (by simp;omega))

theorem loadJ (r : Block) (h : Nat) :
    E r (R h ⋄ J h) (pad (width h-37) K) := by
  obtain ⟨l,c,f⟩ := twentySeven r h (J h)
  apply c.trans
  have a : E r (J h ⋄ key h) (pad (width h-11) K) :=
    elevenK r h (m := width h) (.refl _) (by unfold width;omega)
  exact spend (less a _ (n := width h-12) (by unfold width;omega))
    _ (by simp;unfold width;omega)

inductive Start : Block → Nat → Prop
  | base : Start (.fork dot dot) 1
  | next {a : Block} {i : Nat} (p : Start a i) (b : Block) : Start (.fork a b) (i+1)

structure Fits (r : Block) (h : Nat) : Prop where
  size : 7 ≤ h
  root : E r (eval r (J h)) (pad 54 K)
  slot : E r (eval r (key h)) (pad (width h-h) K)

theorem check (a : Start r h) (b : 7 ≤ h) : Fits r h := by
  have f (s : Block) (i : Nat) (e : Start s i) (d : i ≤ h) :
      E r (eval s (J h)) (pad (dist h+1-i) K) ∧
      E r (eval s (key h)) (pad (width h-i) K) := by
    induction e with
    | base =>
      rw [Nat.add_sub_cancel]
      exact ⟨selfJ _ _,less (.refl _) (key h) (m := width h) (by unfold width;omega)⟩
    | next e v ih =>
      obtain ⟨g,w⟩ := ih (by omega)
      exact ⟨less g (eval v _) (by unfold dist;omega),
        less w (eval v _) (by unfold width;omega)⟩
  obtain ⟨j,k⟩ := f r h a (by omega)
  rw [show dist h+1-h=54 by unfold dist;omega] at j
  exact ⟨b,j,k⟩

end FrontierResearch.SingleBeaconGate

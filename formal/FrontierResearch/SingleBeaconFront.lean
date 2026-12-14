import FrontierResearch.SingleBeaconGate

/-! Compute the selector after the first five arguments in each control. -/
namespace FrontierResearch.SingleBeaconFront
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
open SingleBeaconGate

def Hits (r : Block) (h : Nat) (z : Raw) (j : Nat) :=
  E r (stack z (front r (J h) (B h) z)) (pad (j-5) K)

theorem zero (r : Block) (h : Nat) : Hits r h (R h) (width h-36) :=
  spend (loadJ r h) [eval r (J h),B h,J h,U ⋄ (K ⋄ B h) ⋄ R h]
    (by simp; unfold width; omega)

theorem oneAt (a : E r (eval r (J h)) (pad 54 K)) : Hits r h (pad 1 (R h)) 29 := by
  have d := loadK r h a (n := 27) rfl
  have e := (left (applyK (rule r) (R h) (J h)) _).trans d
  exact spend e [B h,J h,U ⋄ (K ⋄ B h) ⋄ pad 1 (R h)] rfl

theorem one (a : Fits r h) : Hits r h (pad 1 (R h)) 29 := oneAt a.root

theorem two (r : Block) (h : Nat) : Hits r h (pad 2 (R h)) (offset h-24) := by
  have d : E r (R h ⋄ B h) (pad (offset h-27) K) :=
    loadK _ _ (m := offset h) (.refl _) (by unfold offset; omega)
  have e := (left (strip (applyK _ (K ⋄ R h) (J h)) (eval r (J h))) _).trans d
  exact spend e [J h,U ⋄ (K ⋄ B h) ⋄ pad 2 (R h)] (by simp;unfold offset;omega)

theorem three (r : Block) (h : Nat) : Hits r h (pad 3 (R h)) (width h-33) := by
  have e := strip (strip (applyK (rule r) (pad 2 (R h)) (J h)) (eval r (J h))) (B h)
  exact less ((left e _).trans (loadJ r h)) (U ⋄ (K ⋄ B h) ⋄ pad 3 (R h))
    (by unfold width;omega)

theorem four (a : Fits r h) : Hits r h (pad 4 (R h)) (width h-h-47) := by
  have e := strip (strip (strip (applyK (rule r) (pad 3 (R h)) (J h))
    (eval r (J h))) (B h)) (J h)
  let w := U ⋄ (K ⋄ B h) ⋄ pad 4 (R h)
  apply (left e w).trans
  obtain ⟨l,c,f⟩ := twentySeven r h w
  apply c.trans
  have g : E r (w ⋄ key h) (R h) := by
    apply (fire _ _ _ _).trans
    exact strip (strip (strip (applyK _ _ _) _) _) _
  have d := loadK r h a.slot (n := width h-h-27) (by unfold width;omega)
  exact spend ((left g _).trans d) _ (by simp;unfold width;omega)

theorem firstAt (a : E r (eval r (J h)) (pad 54 K)) (y : Raw) : Hits r h (U ⋄ y) 42 := by
  have g := fire r y (J h) (eval r (J h))
  have d := elevenK r h a (n := 43) rfl
  have e := g.trans (left (left (left d _) _) _)
  apply (left (left (left e (B h)) (J h)) (U ⋄ (K ⋄ B h) ⋄ (U ⋄ y))).trans
  exact strip (strip (strip (strip (strip (applyK _ _ _) _) _) _) _) _

theorem first (a : Fits r h) (y : Raw) : Hits r h (U ⋄ y) 42 := firstAt a.root y

theorem secondAt (a : E r (eval r (J h)) (pad 54 K)) (y : Raw) : Hits r h (pad 1 (U ⋄ y)) 53 := by
  have g := applyK (rule r) (U ⋄ y) (J h)
  have d := (left (left g (eval r (J h))) (B h)).trans (fire _ _ _ _)
  apply (left (left d (J h)) (U ⋄ (K ⋄ B h) ⋄ pad 1 (U ⋄ y))).trans
  exact strip (strip (strip (strip (strip (strip a _) _) _) _) _) _

theorem second (a : Fits r h) (y : Raw) : Hits r h (pad 1 (U ⋄ y)) 53 := secondAt a.root y

theorem third (r : Block) (h : Nat) (y : Raw) : Hits r h (pad 2 (U ⋄ y)) (offset h) := by
  have g := strip (applyK (rule r) (K ⋄ (U ⋄ y)) (J h)) (eval r (J h))
  have d := (left (left g (B h)) (J h)).trans (fire _ _ _ _)
  apply (left d (U ⋄ (K ⋄ B h) ⋄ pad 2 (U ⋄ y))).trans
  exact spend (r := r) (x := B h) (m := offset h) (p := K) (.refl _)
    [J h,eval r (J h),y ⋄ J h,J h,U ⋄ (K ⋄ B h) ⋄ pad 2 (U ⋄ y)]
    (by simp;unfold offset;omega)

end FrontierResearch.SingleBeaconFront

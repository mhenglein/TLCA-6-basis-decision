import FrontierResearch.SingleBeaconList

/-! Two short appenders fix the first arguments of the program. -/
namespace FrontierResearch.SingleBeaconPlain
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

def plus3 (C : Raw) := U ⋄ (K ⋄ K) ⋄ C
def plus4 (C : Raw) := W C (U ⋄ (K ⋄ K))
def plain (v : Raw) := plus3 (plus3 (plus3 (A v)))
def long (v : Raw) := plus4 (plus4 (plain v))
def J (h : Nat) := plain (pad (dist h+21) K)
def B (h : Nat) := pad (offset h) K
def key (h : Nat) := pad (width h) K
def Lr (h : Nat) := W (U ⋄ (K ⋄ K)) (long (key h))
def R (h : Nat) := cargo (Lr h)

theorem cleanJ (h : Nat) : pure (J h) := by
  have a : pure (pad (dist h+21) K) := padPure _ rfl
  simp only [J,plain,plus3,A,SingleMachine.pure,a,Bool.and_true]

theorem cleanR (h : Nat) : pure (Lr h) := by
  have a : pure (key h) := padPure _ rfl
  simp only [Lr,W,long,plus4,plain,plus3,A,pad,SingleMachine.pure,a,Bool.and_true]

def Offers (r : Block) (v C : Raw) (n : Nat) := ∀ z, ∃ xs : List Raw,
  E r (C ⋄ z) (stack (z ⋄ v) xs) ∧ xs.length=n

theorem two (r : Block) (v : Raw) : Offers r v (A v) 1 := by
  intro z
  refine ⟨[z],(fire _ _ _ _).trans ?_,rfl⟩
  exact left (plug (applyK _ _ _) (applyK _ _ _)) _

theorem three (a : Offers r v p n) : Offers r v (plus3 p) (n+3) := by
  intro z
  obtain ⟨l,b,c⟩ := a z
  refine ⟨l++[eval r z,K ⋄ K ⋄ z,z],(fire _ _ _ _).trans ?_,?_⟩
  · rw [stack_append]; exact left (left (left b _) _) _
  simp [c]

theorem four (a : Offers r v p n) : Offers r v (plus4 p) (n+4) := by
  intro z
  obtain ⟨l,b,c⟩ := a z
  refine ⟨l++[z,eval r z,K ⋄ K ⋄ z,z],(call _ _ _ _).trans ((fire _ _ _ _).trans ?_),?_⟩
  · rw [stack_append]; exact left (left (left (left b _) _) _) _
  simp [c]

theorem eleven (r : Block) (v : Raw) : Offers r v (plain v) 10 :=
  three (three (three (two _ _)))

theorem twentySeven (r : Block) (h : Nat) (z : Raw) :
    ∃ l : List Raw, E r (R h ⋄ z) (stack (z ⋄ key h ⋄ eval r (key h)) (l++[pad 5 F ⋄ z,z])) ∧
      l.length=23 := by
  let w := U ⋄ (K ⋄ K) ⋄ z
  obtain ⟨l,b,c⟩ := four (four (eleven r (key h))) w
  refine ⟨[K ⋄ K ⋄ key h,key h]++l++[z,z,eval r z],?_,by simp [c]⟩
  apply (call _ _ _ _).trans
  apply (fire _ _ _ _).trans
  have g := (call r (U ⋄ (K ⋄ K)) (long (key h)) z).trans
    (left (b.trans (pass (fire _ _ _ _) l)) z)
  rw [stack_append,stack_append,stack_append]
  exact left (left (left (left g _) _) _) _

theorem decode (r : Block) (h : Nat) :
    E r (R h ⋄ pad 25 K) (pad 4 F) := by
  obtain ⟨l,a,b⟩ := twentySeven r h (pad 25 K)
  apply a.trans
  rw [stack_append]
  have g := spend (r := r) (m := 23) (n := 0) (p := K)
    (strip (applyK _ _ (key h)) (eval r (key h))) l (by omega)
  exact (strip (left g _) _).trans (applyK _ _ _)

end FrontierResearch.SingleBeaconPlain

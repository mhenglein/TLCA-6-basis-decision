import FrontierResearch.SingleBeaconProgram
import FrontierResearch.SingleBeaconSlot

/-! Spacing and purity for the two closed terms. -/
namespace FrontierResearch.SingleBeaconBuild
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
open SingleBeaconFront (Hits)
variable {L : Raw} {req : List (Nat × Raw)}
open SingleBeaconProgram
open SingleBeaconSlot (slots Spaced Gap)

theorem rampSpace (d : n ≤ 6) (h : Nat) :
    Spaced (width h-3*(n+1)) (ramp h n) (width h) := by
  induction n with
  | zero =>
    rw [ramp,Spaced]
    exact ⟨.inl (by unfold width;omega),padPure _ rfl,rfl⟩
  | succ n ih =>
    rw [ramp,seat,Spaced]
    exact ⟨.inl (by unfold width;omega),padPure _ rfl,ih (by omega)⟩

theorem tailSpace (d : t=3 ∨ t=4) (h : Nat) (a : j+6 ≤ width h-36) :
    Spaced j (tail h t) (width h) := by
  simp only [SingleBeaconProgram.tail,Spaced,SingleBeaconProgram.control,seat]
  exact ⟨.inr (.inr a),padPure _ rfl,.inl (by unfold width;omega),padPure _ rfl,
    .inr (.inr (by unfold width;omega)),padPure _ rfl,rampSpace (by omega) h⟩

theorem space (d : t=3 ∨ t=4) (b : 7 ≤ h) : Spaced 3 (requests h t) (width h) := by
  simp only [requests,Spaced,SingleBeaconProgram.control]
  refine ⟨.inr (.inr (by decide)),padPure _ rfl,.inr (.inr (by decide)),padPure _ rfl,
    .inr (.inr (by decide)),padPure _ rfl,.inr (.inr (by unfold dist;omega)),padPure _ rfl,
    .inr (.inr (by unfold dist offset;omega)),padPure _ rfl,
    .inr (.inr (by unfold offset;omega)),padPure _ rfl,?_⟩
  split
  · exact ⟨.inr (.inr (by unfold width offset;omega)),padPure _ rfl,
      tailSpace d h (by unfold width;omega)⟩
  exact tailSpace d h (by unfold width offset;omega)

theorem program (r : Block) (d : t=3 ∨ t=4) (b : 7 ≤ h) :
    ∃ L, pure L ∧ SetUp r h t L := by
  obtain ⟨L,e,g⟩ := slots r (cleanJ h) (B := B h) (padPure _ rfl) (space d b)
  exact ⟨L,e,⟨g⟩⟩

end FrontierResearch.SingleBeaconBuild

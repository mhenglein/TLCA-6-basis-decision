import FrontierResearch.SingleSignalWeight

/-! Fill slot 53 one position early to allow a subsequent gap of five. -/
namespace FrontierResearch.SingleSignalGap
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
open SingleSignalCode
open SingleBeaconSlot (slots Spaced Gap)
variable {f : Code}
open SingleSignalWeight

open SingleBeaconSlot (Built keep weaken initial present place fill)
variable {j0 b0 C : Raw}

theorem putFirst (l : List Raw) (v x y : Raw) : (l ++ [v,x,y])[l.length]? = some v := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem early (a : SingleBeaconSlot.Built r j0 C i req) (b : pure v) :
    SingleBeaconSlot.Built r j0 (W C (A v)) (i+3) ((i+2,v)::req) := by
  refine ⟨by simp [W,A,pad,SingleMachine.pure,b,a.1],fun z => ?_⟩
  obtain ⟨xs,g,l,f⟩ := a.2 z
  refine ⟨xs++[v,C ⋄ z,z],?_,by simp;omega,?_⟩
  · rw [stack_append]
    apply (call _ _ _ _).trans
    exact (left (SingleBeaconStage.openArm _ _ _) _).trans (pass g [v,C ⋄ z,z])
  intro j w e
  rcases List.mem_cons.mp e with p | p
  · cases p
    rw [show i+2-5=xs.length by omega]
    exact putFirst _ _ _ _
  exact keep (f _ _ p) _

theorem repair (r : Block) (a : pure j0) (b : pure b0) (c : pure x) (d : pure y)
    (e : pure z) (g : Spaced 54 req s) :
    ∃ L, pure L ∧ Layout r j0 b0 L s ((29,x)::(42,y)::(53,z)::req) := by
  obtain ⟨_,u⟩ := place (initial r a) c (j := 29) (.inr (.inr (by decide)))
  obtain ⟨_,w⟩ := place u d (j := 42) (.inr (.inr (by decide)))
  obtain ⟨_,v⟩ := place w (v := K) rfl (j := 51) (.inr (.inr (by decide)))
  obtain ⟨C,f⟩ := fill (early v e) g
  have l : SingleBeaconSlot.Built r j0 C s ((29,x)::(42,y)::(53,z)::req) := by
    apply weaken f
    intro p m
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m ⊢
    rcases m with h|h|h|h
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl h)
    exact .inl h
  obtain ⟨L,h,o⟩ := present r b l
  exact ⟨L,h,⟨o⟩⟩

end FrontierResearch.SingleSignalGap

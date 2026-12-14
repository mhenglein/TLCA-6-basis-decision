import FrontierResearch.SingleSharp
import FrontierResearch.Halting
import FrontierResearch.Packed

/-! Consequences of the uniform test. The unrestricted linear target
inherits the halting reduction. A smaller open probe suffices after
the shape restrictions of the projection theorems. -/
namespace FrontierResearch.SingleLimit
open T SingleWire SingleOpen
open SingleSeries (pad)
open SingleDepth (target)
open LastBlock (basis)
open TriadRows (Row)
open Turing

theorem projection (h : Composition c) (d : Nat) :
    Represents (basis c) (target (d+1)) := by
  obtain ⟨_,_,ex,act⟩ := compose h 0
  have g (d : Nat) : ∃ q : T 1, Exposes c q ∧ ∀ z, Conv (q ⬝ z) (pad (d+1) z) := by
    induction d with
    | zero =>
      exact ⟨k,⟨k,.atom (.tail _ (.head _)),rfl,_,.refl _⟩,fun _ => .refl _⟩
    | succ d ih =>
      obtain ⟨q,⟨p,hp,e,_⟩,a⟩ := ih
      have t : Old c q := ⟨_,hp,e⟩
      exact ⟨_,ex (old_k _) t,fun z => (act _ _ _).trans (.ap (.refl _) (a z))⟩
  obtain ⟨_,w,q⟩ := g d
  obtain ⟨t,m,e⟩ := close_under w (q (var none))
  have v := Last.closed (.tail _ (.head _)) m
  have eq : (Last.shut : V 0 → T 0) = (fun i => var (id i)) := by funext i; cases i
  rw [eq,sub_renaming,ren_id] at v
  exact ⟨_,v,e⟩

theorem earlier (m j r : Nat) :
    let c := SingleMany.rule m (j+1) r
    Complete (basis c) ↔ Composition c :=
  ⟨fun h => (required h).2,fun h => (SingleProject.criterion m j r).mpr (projection h _)⟩

theorem last (d : SingleTail.Form) :
    Complete (basis (SingleTail.row d)) ↔
      SingleCopy.allowed d ∧ Composition (SingleTail.row d) :=
  ⟨fun h => ⟨((SingleCriterion.criterion d).mp h).1,(required h).2⟩,
    fun h => (SingleCriterion.criterion d).mpr ⟨h.1,projection h.2 _⟩⟩

theorem remaining :
    Complete (basis SingleThree.remaining) ↔ Composition SingleThree.remaining := by
  let d := SingleTail.Form.mk true [] [] (.fork SingleShape.dot SingleShape.dot) []
  exact (last d).trans ⟨And.right,fun h => ⟨.inl rfl,h⟩⟩

theorem iff_halts (M : TM n a) (xs : List Bool) :
    Represents (basis (Halting.body M xs)) SingleTest.linear ↔ ∃ b, Runs M xs b :=
  (SingleUniform.closed _).symm.trans (Halting.iff_halts M xs)

def Decides (M : TM n a) (P : Row → Prop) :=
  ∀ c, ∃ b, Runs M (Binary.inputBits (basis c)) b ∧ (b = true ↔ P c)

theorem no_decider (M : TM n a) (e : ∀ c, Complete (basis c) ↔ P c) :
    ¬ Decides M P := by
  intro h
  apply Packed.with_K M
  intro c
  obtain ⟨b,r,t⟩ := h c
  exact ⟨b,r,t.trans (e c).symm⟩

theorem closed (M : TM n a) :
    ¬ Decides M (fun c => Represents (basis c) SingleTest.linear) :=
  no_decider M SingleUniform.closed

theorem trace (M : TM n a) : ¬ Decides M SingleObserve.Witness :=
  no_decider M SingleUniform.trace

end FrontierResearch.SingleLimit

import FrontierResearch.SingleHitTargets

/-! The word starts with LLD and then has L or LD pieces. The row carries two trailing copies and has no leading copy. -/
namespace FrontierResearch.SingleHitGrammar
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleHead (Hit Later hit_ap hit_step later_ap later_step no_hit)
open SingleValid (Large Avoids noF notF onX converge stable noLater falseBig)
open SingleYield (ap lift)
open SinglePairing (stack_hit back)
open SingleStation (Network)
open SingleWord (Word rule form net)
open SingleShape (dot)
open SingleArity (trans)

open SingleHitReplay (again)

open SingleHitValid (Safe Standard Exceptional fromValid prior)

inductive Starts : Word → Prop
  | base : Starts (.D (.L .start))
  | left : Starts w → Starts (.L w)
  | pair : Starts w → Starts (.D (.L w))

def initial : Word → Bool
  | .start => false
  | .L w => initial w
  | .D .start => false
  | .D (.L .start) => true
  | .D (.L (.L w)) => initial (.L w)
  | .D (.L (.D w)) => initial (.D w)
  | .D (.D _) => false

theorem reflect (w : Word) : initial w=true ↔ Starts w := by
  match w with
  | .start => exact ⟨fun h => by contradiction,fun h => by cases h⟩
  | .L w => exact ⟨fun h => .left ((reflect w).mp h),fun h => by cases h with
    | left t => exact (reflect w).mpr t⟩
  | .D .start | .D (.D _) => exact ⟨fun h => by contradiction,fun h => by cases h⟩
  | .D (.L .start) => exact ⟨fun _ => .base,fun _ => rfl⟩
  | .D (.L (.L w)) => exact ⟨fun h => .pair ((reflect (.L w)).mp h),fun h => by cases h with
    | pair t => exact (reflect (.L w)).mpr t⟩
  | .D (.L (.D w)) => exact ⟨fun h => .pair ((reflect (.D w)).mp h),fun h => by cases h with
    | pair t => exact (reflect (.D w)).mpr t⟩

def test : Word → Bool
  | .L w => initial w
  | _ => false

def row (w : Word) := rule [] w [dot]

theorem fire (w : Word) (a b z : Raw) :
    Step (row w) (.u ⋄ a ⋄ b ⋄ z) (b ⋄ form a z w ⋄ a ⋄ a) :=
  (net [] w [dot]).move a b z

theorem eq (w : Word) (a b z : Raw) :
    run a b z (row w)=b ⋄ form a z w ⋄ a ⋄ a :=
  SingleSuffix.unique .u (fire w a b z)

theorem hit (h : Path c v F) (w : Word) (z : Raw) : Hit c (form v z w) := by
  obtain ⟨l,_,e⟩ := SingleWord.center w v z
  rw [e]
  exact stack_hit ⟨_,h,rfl⟩ l

theorem later (h : Hit (row w) p) (q : Raw) : Later (row w) (.u ⋄ q ⋄ p) := by
  refine ⟨1,(hit_step (fire w q p X)).mpr ?_⟩
  exact hit_ap (hit_ap (hit_ap h _) _) _

end FrontierResearch.SingleHitGrammar

import FrontierResearch.SingleInternal

/-! Read the word after its last DD as a sequence of L and LD pieces, beginning with a single L. The empty prefix acts as identity. -/
namespace FrontierResearch.SingleOneTail
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
variable {s : Spec}

open SingleShortBlock (test doubleEnd)
open SingleHot (HasD)

inductive Route : Option Word → Word → Prop
  | start : Route none .start
  | resume : Route (some w) (.L (.D (.D w)))
  | single : Route a w → Route a (.L w)
  | both : Route a w → Route a (.D (.L w))

variable {a : Option Word} {w : Word}

theorem twoD (h : doubleEnd w) : ∃ u, w = .D (.D u) := by
  cases w with
  | D u => cases u <;> first | contradiction | exact ⟨_,rfl⟩
  | _ => contradiction

theorem route (r : Nat) (w : Word) :
    doubleEnd w = false → test 1 r w = false → ∃ a, Route a w := by
  match w with
  | .start => exact fun _ _ => ⟨_,.start⟩
  | .L w =>
    intro _ v
    cases e : doubleEnd w with
    | true =>
      obtain ⟨_,rfl⟩ := twoD e
      exact ⟨_,.resume⟩
    | false =>
      obtain ⟨a,p⟩ := route r w e v
      exact ⟨_,.single p⟩
  | .D .start => intro _ h;contradiction
  | .D (.D _) => intro h;contradiction
  | .D (.L w) =>
    intro _ h
    rw [test,Bool.or_eq_false_iff] at h
    obtain ⟨a,p⟩ := route r w h.1 h.2
    exact ⟨_,.both p⟩

def base (s : Spec) : Option Word → T n → T n
  | none => id
  | some w => SingleWordStock.sigma s w

def term (s : Spec) (w : Word) (x : T n) := spell (U s) x w

theorem appends (h : s.m = 1) (g : HasD s.w) (a : Option Word) :
    ∃ t, ∀ {n} (x : T n), Added x t (base s a x) := by
  cases a with
  | none => exact ⟨0,fun x => .same (.refl _)⟩
  | some w =>
    obtain ⟨t,_,b⟩ := SingleInternal.appends (s := s) (by unfold M;omega) (by omega) g w
    exact ⟨_,b⟩

theorem ends (e : Route a w) :
    (∃ t, w = .D (.L t)) ∨ w = .start ∨ ∃ t, w = .L t := by
  cases e with
  | start => exact .inr (.inl rfl)
  | resume | single => exact .inr (.inr ⟨_,rfl⟩)
  | both => exact .inl ⟨_,rfl⟩

theorem count (g : HasD w) (e : Route a w) : 2 ≤ lefts w ∧ 1 ≤ rights w := by
  have f : ∀ v : Word, (∃ j, v = SingleHot.power j) ∨ 1 ≤ rights v := by
    intro v
    induction v with
    | start => exact .inl ⟨0,rfl⟩
    | L _ ih =>
      rcases ih with ⟨j,rfl⟩|h
      · exact .inl ⟨j+1,rfl⟩
      exact .inr h
    | D v _ => exact .inr (Nat.succ_pos _)
  rcases f w with ⟨j,q⟩|b
  · exact (g j q).elim
  refine ⟨?_,b⟩
  rcases ends e with ⟨_,rfl⟩|rfl|⟨_,rfl⟩
  · exact Nat.succ_le_succ (positive _)
  · contradiction
  · exact Nat.succ_le_succ (positive _)

end FrontierResearch.SingleOneTail

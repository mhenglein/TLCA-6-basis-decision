import FrontierResearch.SingleArbitrary1215Series

/-! The sequence has fixed, syntactic one-hole contexts. The definition
of Once excludes both a duplicated hole and a missing one. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open SinglePayload (hits)
open SingleFollow (fst snd thd)

inductive OnlyT : Row → Prop
  | leaf : OnlyT gr
  | fork {a b} : OnlyT a → OnlyT b → OnlyT (.fork a b)

inductive Once (allow : Row → Prop) : (Row → Row) → Prop
  | hole : Once allow id
  | left {f b} : Once allow f → allow b → Once allow (fun x => .fork (f x) b)
  | right {f a} : allow a → Once allow f → Once allow (fun x => .fork a (f x))

variable {f : Row → Row} {a b : Row} {allow : Row → Prop}

theorem Once.adds (c : Once allow f) (i : V 3) :
    ∃ d, ∀ y, hits i (f y) = hits i y + d := by
  induction c with
  | hole => exact ⟨0,fun _ => rfl⟩
  | @left f b _ _ ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨d + hits i b,fun y => by rw [hits,h,Nat.add_assoc]⟩
  | @right f a _ _ ih =>
    obtain ⟨d,h⟩ := ih
    exact ⟨hits i a + d,fun y => by rw [hits,h,Nat.add_left_comm]⟩

theorem onlyMap : Compatible (@Body.fork 3) unitOp (fun r _ => OnlyT r) :=
  ⟨fun h g => .fork h g⟩

theorem kOnly : OnlyT kRow := onlyMap.key (T := ()) .leaf
theorem gOnly : OnlyT gRow := onlyMap.get (K := ()) (T := ()) kOnly .leaf
theorem tPart (m : CL) : OnlyT (part m) :=
  onlyMap.code (K := ()) (G := ()) kOnly gOnly m

theorem addArg (close : ∀ {u v}, allow u → allow v → allow (.fork u v))
    (j : Once allow f) (va : allow a) (k : allow kRow)
    (g : allow gRow) (s : allow (tag Body.fork kRow 6)) :
    Once allow (fun x => star Body.fork kRow gRow a (f x)) := by
  have h {u v} (c : Once allow u) (w : allow v) :
      Once allow (fun x => pair Body.fork kRow gRow v (u x)) := by
    unfold pair single
    exact .right (close g w) (.left (.right g c) k)
  exact .left (h (h (h j va) g) k) s

/-- All extra leaves in one block are occurrences of t. -/
def block (z : Row) := star Body.fork kRow gRow (part Turing.next) z
def seed := part .k

theorem blockOnce : Once OnlyT block :=
  addArg (f := id) OnlyT.fork .hole (tPart Turing.next) kOnly gOnly (onlyMap.tag (K := ()) kOnly 6)

theorem seedOnly : OnlyT seed := tPart .k

end FrontierResearch.SingleArbitrary1215

import FrontierResearch.First1215Series

/-! The sequence has fixed, syntactic one-hole contexts. The definition
of Once excludes both a duplicated hole and a missing one. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open SinglePayload (hits)
open SingleFollow (fst snd thd)

inductive OnlyT : Row → Prop
  | leaf : OnlyT kr
  | fork {a b} : OnlyT a → OnlyT b → OnlyT (.fork a b)

open SingleArbitrary1215 (Once)

theorem onlyMap : Compatible (@Body.fork 3) unitOp (fun r _ => OnlyT r) :=
  ⟨fun h g => .fork h g⟩

theorem kOnly : OnlyT kRow := onlyMap.key (T := ()) .leaf
theorem gOnly : OnlyT gRow := onlyMap.get (K := ()) (T := ()) kOnly .leaf
theorem tPart (m : CL) : OnlyT (part m) :=
  onlyMap.code (K := ()) (G := ()) kOnly gOnly m

variable {f : Row → Row} {a b : Row} {allow : Row → Prop}

theorem addArg (close : ∀ {u v}, allow u → allow v → allow (.fork u v))
    (j : Once allow f) (va : allow a) (k : allow kRow)
    (g : allow gRow) (s : allow (tag Body.fork kRow 3)) :
    Once allow (fun x => star Body.fork kRow gRow a (f x)) := by
  have pd {v} (h : allow v) := close k (close k h)
  have put {v} (h : allow v) := pd (close g (pd h))
  have mk {u} (h : Once allow u) {v} (w : allow v) :
      Once allow (fun x => make Body.fork kRow gRow (u x) v) :=
    .left (.right g h) (put w)
  have ext {u} (h : Once allow u) {v} (w : allow v) :
      Once allow (fun x => pair Body.fork kRow gRow v (u x)) :=
    mk (.right (close g k) (.right k (.right k (.right g (.right k (.right k h)))))) w
  exact .left (.left (.right g (ext (ext j va) g)) s) k

/-- All extra leaves in one block are occurrences of t. -/
def block (z : Row) := star Body.fork kRow gRow (part Turing.next) z
def seed := part .k

theorem blockOnce : Once OnlyT block :=
  addArg (f := id) OnlyT.fork .hole (tPart Turing.next) kOnly gOnly (onlyMap.tag (K := ()) kOnly 3)

theorem seedOnly : OnlyT seed := tPart .k

end FrontierResearch.First1215

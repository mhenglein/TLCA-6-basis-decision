import FrontierResearch.Last1215Modes

/-! Recover the return record in pairs of calls. The final test
is closed via the whole-head criterion and never uses η. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open T Parallel Head
open HaltCost (Strict)
open SingleArbitrary1215 (toSteps rawPath dropK feed fill tw reduceTag selectFirst selectLast)
open Cancel (steps_conv)

variable {n h : Nat} {m : CL} {g a b d p q s t x y z : T n}

section Operators
variable {α : Type} (op : α → α → α)

def stage (k g a b : α) := op (op g a) (op (op g b) (runner op k g))

def build (k g : α) : Nat → α
  | 0 => stage op k g g (op g (table op k g k k))
  | i+1 => stage op k g k (build k g i)

def project (k g : α) := op (op g (build op k g 9)) (op g (op k (tag op k 6)))
end Operators

section Map
variable {α β : Type} {o : α → α → α} {u : β → β → β} {r : α → β → Prop}
variable {k g a b : α} {K G A B : β}

theorem Morph.stage (h : Morph o u r) (v : r k K) (w : r g G) (i : r a A) (j : r b B) :
    r (stage o k g a b) (stage u K G A B) :=
  h.ap (h.ap w i) (h.ap (h.ap w j) (h.runner v w))

theorem Morph.build (h : Morph o u r) (v : r k K) (w : r g G) (i : Nat) :
    r (build o k g i) (build u K G i) := by
  induction i with
  | zero => exact h.stage v w w (h.ap w (h.table v w v v))
  | succ _ b => exact h.stage v w v b

theorem Morph.project (h : Morph o u r) (v : r k K) (w : r g G) :
    r (project o k g) (project u K G) :=
  h.ap (h.ap w (h.build v w 9)) (h.ap w (h.ap v (h.tag v 6)))
end Map

theorem two (u : Acts m h g) (ok : Success m g) (v : Steps (b ⬝ (a ⬝ x)) (ret g y)) :
    Steps (stage T.ap k g a b ⬝ x) (ret g y) := by
  let c := runner T.ap k g
  let p := a ⬝ x
  let args := [rest m h p,p ⬝ p,rest m h x,x ⬝ x]
  have t := (emit u a (g ⬝ b ⬝ c) x).trans (fill (emit u b c p) [rest m h x,x ⬝ x])
  have j := ((Steps.refl c).app v).trans ((toSteps (run u (ret g y))).trans (returns u ok y))
  exact t.trans ((fill j args).trans (remove args (ret g y)))

theorem stages (u : Acts m h g) (ok : Success m g) (x : T n) (i : Nat) :
    Steps (build T.ap k g i ⬝ x) (ret g (pad T.ap k i x)) := by
  induction i generalizing x with
  | zero => exact two u ok (.refl _)
  | succ i ih =>
    have z := ih (k ⬝ x)
    have eq : pad T.ap k i (k ⬝ x) = pad T.ap k (i+1) x := by
      rw [show k ⬝ x = pad T.ap k 1 x from rfl,padAdd,Nat.add_comm]
    rw [eq] at z
    exact two u ok z

theorem three (u : Acts m h g) (ok : Success m g) (x : T n) :
    Steps (project T.ap k g ⬝ x) (pad T.ap k 3 x) := by
  let y := pad T.ap k 9 x
  let args := (rest m h (tw 6)::(tail3 m h (tw 6)).tail) ++ tail3 m h x
  have a := receive u (build T.ap k g 9) (k ⬝ tw 6) x
  have b := ((stages u ok x 9).app (dropK (tw 6) (rest m h x))).trans (payload u k k y)
  exact a.trans ((fill b (tail3 m h x)).trans (remove args (pad T.ap k 3 x)))

open SingleTrace (Raw interp F X)
open SingleStore (closed)

theorem projection (ok : Success m (ruleTerm m h 2)) : SingleProbe.Test (body m h) 3 := by
  have cl : Morph Raw.ap SingleArbitrary1215.unitOp (fun p _ => closed p) :=
    ⟨fun i j => And.intro i j⟩
  have f : Morph Raw.ap T.ap (fun p q => interp (body m h) p = q) := by
    constructor
    intro a b c d t v
    rw [SingleTrace.interp,t,v]
  let d := project Raw.ap .k .u
  have e : interp (body m h) d = project T.ap k (ruleTerm m h 2) :=
    f.project (k := .k) (g := .u) rfl rfl
  have z : closed d := cl.project (K := ()) (G := ()) (k := Raw.k) (g := Raw.u)
    (show closed Raw.k from trivial) (show closed Raw.u from trivial)
  refine ⟨d,z,?_⟩
  let x := interp (body m h) F
  let y := interp (body m h) X
  apply SingleTrace.bare
  change Conv (interp (body m h) d ⬝ x ⬝ y ⬝ y ⬝ y) x
  rw [e]
  exact steps_conv ((fill (three (acts m h 2) ok x) [y,y,y]).trans (remove [y,y,y] x))

theorem criterion (m : CL) (h : Nat) :
    Complete (input m h) ↔ SingleProbe.Test (body m h) 3 := by
  let d := block Body.fork SingleShape.dot m h
  let f := SingleTail.Form.mk true [] [] d [.fork SingleShape.dot SingleShape.dot]
  have r : Morph (@Body.fork 1) (@Body.fork 3) (fun b c => LastBlock.last b = c) := by
    constructor
    intro a b c d p q
    rw [LastBlock.last,p,q]
  have e : SingleTail.row f = body m h := by
    change wrap (LastBlock.last d) = wrap (block Body.fork hole m h)
    exact congrArg wrap (r.block (z := SingleShape.dot) (Z := hole) rfl m h)
  have v := SingleCriterion.trace f
  rw [e] at v
  exact v.trans ⟨And.right, fun a => ⟨.inl rfl,a⟩⟩

theorem sufficient (ok : Success m (ruleTerm m h 2)) : Complete (input m h) :=
  (criterion m h).mpr (projection ok)

end FrontierResearch.Last1215

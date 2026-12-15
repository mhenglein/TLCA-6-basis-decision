import FrontierResearch.Last1215Decode

/-! One-step laws for the two head contractions, including all
partial operators. They give deterministic rejections on short stacks. -/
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

open SingleTrace (Raw X F)

theorem cell (g : T n) (p : Raw) (s : List Raw) :
    Steps (cells g (p::s)) (cons g (value g p) (cells g s)) := .refl _

theorem takeK (u : Acts m h g) (a b : Raw) (s : List Raw) :
    Steps (answer g .k (a::b::s)) (job g a s) := by
  let p := cell g a (b::s)
  have q : Steps _ (cons g (value g b) (cells g s)) := tail u p
  have v := (betaMap n).invoke (.refl k) (.refl g) (top u p) (tail u q)
  refine (pickK u _).trans ?_
  unfold doK
  exact (nonempty u p _).trans ((nonempty u q _).trans v)

theorem takeS (u : Acts m h g) (a b x : Raw) (s : List Raw) :
    Steps (answer g .u (a::b::x::s)) (job g a (x::(.ap b x)::s)) := by
  let p := cell g a (b::x::s)
  have q : Steps _ (cons g (value g b) (cells g (x::s))) := tail u p
  have r : Steps _ (cons g (value g x) (cells g s)) := tail u q
  have f := betaMap n
  have d := f.node (.refl k) (.refl g) (top u q) (top u r)
  have y := f.push (.refl k) (.refl g) d (tail u r)
  have v := f.invoke (.refl k) (.refl g) (top u p) (f.push (.refl k) (.refl g) (top u r) y)
  refine (pickS u _).trans ?_
  unfold doS
  exact (nonempty u p _).trans ((nonempty u q _).trans ((nonempty u r _).trans v))

theorem shortK (u : Acts m h g) (s : List Raw) (l : s.length < 2) :
    Steps (answer g .k s) (k ⬝ k) := by
  refine (pickK u _).trans ?_
  match s with
  | [] => exact underflow u (.refl (empty T.ap k g)) _
  | [a] =>
    let p := cell g a []
    exact (nonempty u p _).trans (underflow u (tail u p) _)
  | _::_::_ => simp at l; omega

theorem shortS (u : Acts m h g) (s : List Raw) (l : s.length < 3) :
    Steps (answer g .u s) (k ⬝ k) := by
  refine (pickS u _).trans ?_
  match s with
  | [] => exact underflow u (.refl (empty T.ap k g)) _
  | [a] =>
    let p := cell g a []
    exact (nonempty u p _).trans (underflow u (tail u p) _)
  | [a,b] =>
    let p := cell g a [b]
    have q : Steps _ (cons g (value g b) (cells g [])) := tail u p
    exact (nonempty u p _).trans ((nonempty u q _).trans (underflow u (tail u q) _))
  | _::_::_::_ => simp at l; omega

theorem advance (u : Acts m h g) {a : Raw} {s : List Raw} (e : Steps (answer g a s) y) :
    Strict (job g a s) (trail T.ap k (h+32) y) :=
  HaltCost.extend (compute u (obj g (value g a) (cells g s)))
    ((betaMap n).trail (.refl k) (h+32) e)

end FrontierResearch.Last1215

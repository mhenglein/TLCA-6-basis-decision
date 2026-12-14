import FrontierResearch.SingleOrbitInner

/-! A sufficient tree test for both return equations. Adapt SingleSymbol to raw traces. -/
namespace FrontierResearch.SingleOrbitCheck
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleMachine (Eqv arg)
local notation "K" => Raw.k
local notation "U" => Raw.u
open SingleShape (Block dot)
open SingleStaged (pad value)
open LastBlock (basis last)
open SingleTail (Form row)
variable {c : Row} {r : Block} {p q x y z t a b s : Raw} {n i j : Nat}
open SingleOrbitBase

inductive Cell
  | skip
  | seed
  | k
  | wrap (x : Cell)
deriving DecidableEq

def Has (c : Row) (t : Raw) : Cell → Raw → Prop
  | .skip, _ => True
  | .seed, v => Eqv c v t
  | .k, v => Eqv c v K
  | .wrap u, v => ∃ x, Eqv c v (K ⋄ x) ∧ Has c t u x

def act (a : Cell) : Cell → Cell → Cell
  | .k, b => .wrap b
  | .wrap u, _ => u
  | .seed, .seed => a
  | _, _ => .skip

def compute (a : Cell) : Block → Cell
  | .leaf _ => .seed
  | .fork u v => act a (compute a u) (compute a v)

variable {u v w : Cell}

theorem carry (e : Eqv c p q) (a : Has c t u q) : Has c t u p := by
  cases u with
  | skip => trivial
  | seed | k => exact e.trans a
  | wrap u =>
    obtain ⟨x,b,h⟩ := a
    exact ⟨x,e.trans b,h⟩

theorem soundAct (d : Has c t w (t ⋄ t)) (a : Has c t u p) (b : Has c t v q) :
    Has c t (act w u v) (p ⋄ q) := by
  cases u with
  | skip => trivial
  | k => exact ⟨q,left a q,b⟩
  | wrap u =>
    obtain ⟨x,e,f⟩ := a
    exact carry (strip e q) f
  | seed =>
    cases v with
    | seed => exact carry (plug a b) d
    | _ => trivial

theorem sound (r : Block) (d : Has c t w (t ⋄ t)) : Has c t (compute w r) (eval r t) := by
  induction r with
  | leaf => exact Conv.refl _
  | fork _ _ a b => exact soundAct d a b

theorem holds (a : compute (.wrap .seed) r = .wrap .seed) : Holds r := by
  intro c t h
  have u := sound (w:=.wrap .seed) (c:=c) (t:=t) r ⟨t,h,.refl _⟩
  rw [a] at u
  obtain ⟨y,g,b⟩ := u
  exact g.trans (arg _ b)

theorem sends (a : compute .k r = .k) : Sends r := by
  intro c t h
  have u := sound (w:=.k) (c:=c) (t:=t) r h
  rw [a] at u
  exact u

open SingleOrbitSides (front back inner)

theorem positive (a : compute (.wrap .seed) r = .wrap .seed) :
    Complete (basis (row (front r))) ∧
    (compute .k r = .k → Complete (basis (row (back r))) ∧ Complete (basis (row (inner r)))) :=
  ⟨SingleOrbitSides.frontYes (holds a),fun b =>
    ⟨SingleOrbitSides.backYes (holds a) (sends b),SingleOrbitInner.innerYes (holds a) (sends b)⟩⟩

end FrontierResearch.SingleOrbitCheck

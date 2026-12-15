import FrontierResearch.RankMachine
import FrontierResearch.SingleArbitrary1215Gate

/-! The reduction is a syntax tree. All definitions with parameter op
work with ordinary application, with constructor Body.fork, or with
an operation counting the leaves of the expanded expression. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

section Macros
variable {α : Type} (op : α → α → α)

def pad (k : α) : Nat → α → α
  | 0, a => a
  | i+1, a => op k (pad k i a)

def single (k g b : α) := op (op g b) k
def pair (k g a b : α) := op (op g a) (single op k g b)
def first (k a : α) := op a (tag op k 7)
def second (k a : α) := op (op a (tag op k 8)) k

def star (k g a b : α) :=
  op (pair op k g k (pair op k g g (pair op k g a b))) (tag op k 6)

def state (k g : α) (i : Nat) (d : α) := pair op k g (tag op k i) d

def cases5 (k g s d b : α) :=
  choice op s
    (state op k g 1 b) d
    (state op k g 3 b)
    (state op k g 4 (pair op k g d b))
    (star op k g (star op k g (first op k d) b) (star op k g (second op k d) b))

def dispatch (k g a b : α) := cases5 op k g (first op k a) (second op k a) b

def execute (k q : α) :=
  let data := second op k q
  dispatch op k (first op k q) (first op k data) (second op k data)

def code (k g : α) : CL → α
  | .k => state op k g 0 k
  | .s => state op k g 2 k
  | .ap f a => star op k g (code k g f) (code k g a)

def test (k g : α) (m : CL) := star op k g (code op k g (.ap m .k)) k

def select (s a b : α) := op (op (op s (op s a)) b) s
def key (t : α) := op (op t t) t

def get (k t : α) :=
  let h := op (op (op (op (op t (tag op k 7)) k) k) k) (tag op k 3)
  op (op (op (op h k) k) k) k

def dummy (k t : α) :=
  let h := op (op (op (op (op t (tag op k 4)) k) k) k) k
  select op h (tag op k 18) (tag op k 8)

def use (k g y d : α) := op (op (op g y) (tag op k 3)) d
def pick (k g a b : α) := select op (use op k g k k) a b
def program (k g : α) (m : CL) := pick op k g (test op k g m) k

def inner (k g d p x : α) :=
  op (op p (use op k g (op (op k x) k) d)) g

def repeatUse (k g : α) : Nat → α → α
  | 0, y => y
  | i+1, y => use op k g (repeatUse k g i y) k

def middle (k g t y : α) :=
  let q := second op k t
  let f₀ := pick op k g (first op k q) k
  let f₁ := pick op k g (second op k q) k
  repeatUse op k g 15 (pad op k 13 (op f₀ (op f₁ y)))

def front (m : CL) (t x : α) :=
  let k := key op t
  let g := get op k t
  middle op k g t (inner op k g (dummy op k t) (program op k g m) x)

def field (t : α) := op t (tag op (key op t) 2)
def instruction (t : α) := op (key op t) (execute op (key op t) (field op t))
def expand (m : CL) (a t x : α) :=
  op (op (op (op (op t (front op m t x)) t) (instruction op t)) a) (field op t)
end Macros

def body (m : CL) : Row := expand Body.fork m kr gr hole
def input (m : CL) := basis (body m)

theorem literal (m : CL) : body m =
    shell (front Body.fork m gr hole) (instruction Body.fork gr) (field Body.fork gr) := rfl

theorem distinct (m : CL) : (input m).Nodup := by
  simp only [input,LastBlock.basis,List.nodup_cons,List.mem_singleton,List.not_mem_nil,
    List.nodup_nil,not_false_eq_true,and_true]
  intro h
  cases h

end FrontierResearch.SingleArbitrary1215

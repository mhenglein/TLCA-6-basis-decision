import FrontierResearch.RankMachine
import FrontierResearch.First1215Gate

/-! The reduction is a syntax tree. All definitions with parameter op
work with ordinary application, with constructor Body.fork, or with
an operation counting the leaves of the expanded expression. -/
namespace FrontierResearch.First1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

section Macros
variable {α : Type} (op : α → α → α)

def pad (k : α) : Nat → α → α
  | 0, a => a
  | i+1, a => op k (pad k i a)

def make (k g t a : α) := op (op g t) (pad op k 2 (op g (pad op k 2 a)))
def single (k g b : α) := make op k g k b
def pair (k g a b : α) := make op k g (single op k g b) a
def first (k a : α) := op a (tag op k 6)
def second (k a : α) := op (op a (tag op k 8)) k

def star (k g a b : α) :=
  op (op (op g (pair op k g g (pair op k g a b))) (tag op k 3)) k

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
  let q := op (op t (tag op k 7)) (tag op k 6)
  op (op (op (op (op (op (op q k) k) k) k) k) k) k

def use (k g y d : α) := op (op (op g y) (tag op k 4)) d
def pick (k g a b : α) := select op (use op k g k k) a b
def program (k g : α) (m : CL) := pick op k g (test op k g m) k

def inner (k g d p x : α) :=
  op (op p (use op k g (op (op k x) k) d)) g

def repeatUse (k g : α) : Nat → α → α
  | 0, y => y
  | i+1, y => use op k g (repeatUse k g i y) k

def middle (k g t y : α) :=
  let q := first op k t
  let f₀ := pick op k g (first op k q) k
  let f₁ := pick op k g (second op k q) k
  repeatUse op k g 4 (pad op k 2 (op f₀ (op f₁ y)))

def front (m : CL) (t x : α) :=
  let k := key op t
  let g := get op k t
  middle op k g t (inner op k g (tag op k 18) (program op k g m) x)

def field (t : α) := first op (key op t) t
def instruction (t : α) := op (key op t) (execute op (key op t) t)
def expand (m : CL) (t b x : α) :=
  op (op (op (op (op (op b t) t) (front op m t x)) (instruction op t)) t) (field op t)
end Macros

def body (m : CL) : Row := expand Body.fork m kr gr hole
def input (m : CL) := basis (body m)

theorem literal (m : CL) : body m =
    shell (front Body.fork m kr hole) (instruction Body.fork kr) (field Body.fork kr) := rfl

theorem distinct (m : CL) : (input m).Nodup := by
  simp only [input,LastBlock.basis,List.nodup_cons,List.mem_singleton,List.not_mem_nil,
    List.nodup_nil,not_false_eq_true,and_true]
  intro h
  cases h

end FrontierResearch.First1215

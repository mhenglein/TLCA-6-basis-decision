import FrontierResearch.Last1215Tree
import FrontierResearch.SingleArbitrary1215Choice

/-! Encoding of a head evaluator. The only recursive definitions
used to form an input are recursions on finite syntax or a number.
A transition calls the rule by reading g from the current record. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)

section Expressions
variable {α : Type} (op : α → α → α)

def readout (k g a c : α) :=
  op (op g (op g (op k a))) (op g (op k c))

def pair (k g a b : α) :=
  readout op k g (pad op k 4 a) (pad op k 3 b)

def data (k g d q : α) := pair op k g d (pair op k g g q)
def table (k g d q : α) :=
  readout op k g (tag op k 19) (pad op k 7 (data op k g d q))

def marker (k g d q y : α) := op (op g (table op k g d q)) (op g y)
def runner (k g : α) := op (op g k) (op k k)
def call (k g q : α) := op (runner op k g) (marker op k g (op k k) q k)
def invoke (k g t s : α) := call op k g (pair op k g t s)

def atom (k g : α) (i : Nat) := pair op k g (tag op k i) k
def node (k g a b : α) := pair op k g (tag op k 2) (pair op k g a b)
def encode (k g : α) : CL → α
  | .k => atom op k g 0
  | .s => atom op k g 1
  | .ap f x => node op k g (encode k g f) (encode k g x)

def empty (k g : α) := pair op k g (op k k) k
def push (k g x s : α) := pair op k g k (pair op k g x s)

def initial (k g : α) :=
  push op k g (atom op k g 4) (push op k g (atom op k g 3) (empty op k g))

def test (k g : α) (m : CL) := invoke op k g (encode op k g m) (initial op k g)

def hd (k s : α) := op (field op k s) k
def tl (k s : α) := field op k (field op k s)
def guard (k s y : α) := select op (op s k) y (op k k)

def doK (k g s : α) :=
  let u := tl op k s
  guard op k s (guard op k u (invoke op k g (hd op k s) (tl op k u)))

def doS (k g s : α) :=
  let u := tl op k s
  let v := tl op k u
  let x := hd op k v
  let r := push op k g (node op k g (hd op k u) x) (tl op k v)
  let go := invoke op k g (hd op k s) (push op k g x r)
  guard op k s (guard op k u (guard op k v go))

def doAp (k g d s : α) := invoke op k g (op d k) (push op k g (field op k d) s)
def doStop (k s : α) := select op (op s k) (op k k) k

def dispatch (k g t d s : α) :=
  choice op t (doK op k g s) (doS op k g s)
    (doAp op k g d s) (doStop op k s) (op k k)

def execute (k g q : α) :=
  let t := op q k
  dispatch op k g (op t k) (field op k t) (field op k q)

def switch (k g z : α) :=
  let d := field op k z
  select op (op d k) k (op k (execute op k g (tl op k d)))

def block (z : α) (m : CL) (h : Nat) :=
  let k := key op z
  let g := engine op k z
  gate op z (switch op k g z) (test op k g m) h

def expand (a b z : α) (m : CL) (h : Nat) := shell op a b z (block op z m h)
end Expressions

def jump := switch Body.fork kRow gRow hole
def start (m : CL) := test Body.fork kRow gRow m
def body (m : CL) (h : Nat) := expand Body.fork kr gr hole m h
def input (m : CL) (h : Nat) := LastBlock.basis (body m h)

theorem literal (m : CL) (h : Nat) : body m h = wrap (gated jump (start m) h) := rfl

end FrontierResearch.Last1215

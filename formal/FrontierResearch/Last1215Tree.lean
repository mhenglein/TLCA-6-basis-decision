import FrontierResearch.SingleTimeBase
import FrontierResearch.RankMachine

/-! Finite syntax of the gate. J is the mode switch, P is the program
test. All constants in the gate are built from the same third input. -/
namespace FrontierResearch.Last1215
open SingleTrace
open TriadRows (Row kr gr hole)

open RankMachine (tag)

section Definitions
variable {α : Type} (op : α → α → α)

def pad (k : α) : Nat → α → α
  | 0, x => x
  | n+1, x => op k (pad k n x)

def trail (q : α) : Nat → α → α
  | 0, x => x
  | n+1, x => op (trail q n x) q

def key (z : α) := op z z
def field (k t : α) := op t (tag op k 2)
def engine (k z : α) := op (field op k (field op k z)) k
def check (g v t k : α) := op (op (op g v) t) k

def layer (k g y : α) :=
  let v := pad op k 6 y
  let a := check op g v (tag op k 3) k
  op a (op a (check op g v k k))

def layers (k g z : α) : Nat → α
  | 0 => z
  | n+1 => layer op k g (layers k g z n)

def core (z j p : α) (h : Nat) :=
  let k := key op z
  op j (pad op p 5 (pad op k h (layers op k (engine op k z) z 5)))

def gate (z j p : α) (h : Nat) :=
  trail op (key op z) (h+32) (core op z j p h)

def shell (a b z r : α) := op (op (op b (op a z)) r) (key op z)
end Definitions

abbrev kRow : Row := key Body.fork hole
abbrev gRow : Row := engine Body.fork kRow hole
abbrev protect (j p : Row) (h : Nat) := core Body.fork hole j p h
abbrev gated (j p : Row) (h : Nat) := gate Body.fork hole j p h
abbrev wrap (r : Row) : Row := shell Body.fork kr gr hole r

theorem runPad (a b z : Raw) (d : Row) (i : Nat) (x : Row) :
    run a b z (pad Body.fork d i x) = pad Raw.ap (run a b z d) i (run a b z x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pad,run,ih,pad]

end FrontierResearch.Last1215

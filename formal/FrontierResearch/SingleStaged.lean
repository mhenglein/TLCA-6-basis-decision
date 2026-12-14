import FrontierResearch.SingleMachine

/-! A reusable self-application equation for arbitrarily long stage lists. -/
namespace FrontierResearch.SingleStaged
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleMachine (Eqv arg)
open SingleTail (Form row)
open LastBlock (basis)
variable {c : Row} {p q t : Raw} {l : List Raw}

structure Kit (c : Row) where
  W : Raw → Raw → Raw
  fire : ∀ a b x, Eqv c (W a b ⋄ x) (b ⋄ (a ⋄ x) ⋄ (x ⋄ x))

def G (k : Kit c) := k.W .k (.k ⋄ .k)

def seq (k : Kit c) (H : Raw) : List Raw → Raw
  | [] => H
  | f::l => k.W f (k.W (seq k H l) (G k))

def value (H : Raw) : List Raw → Raw → Raw
  | [], z => H ⋄ z
  | f::l, z => value H l (f ⋄ z)

def program (k : Kit c) (H L : Raw) (l : List Raw) := k.W (seq k H l) L

theorem give (k : Kit c) (v : Eqv c (t ⋄ t) (.k ⋄ t)) :
    Eqv c (G k ⋄ t ⋄ p ⋄ q) t := by
  apply (SingleMachine.push (SingleMachine.push (k.fire .k (.k ⋄ .k) t) p) q).trans
  apply (SingleMachine.check c 7 (.k ⋄ .k ⋄ (.k ⋄ t) ⋄ (t ⋄ t) ⋄ p ⋄ q)
    (t ⋄ t ⋄ q) (by rfl)).trans
  exact (SingleMachine.push v q).trans (SingleLive.equation .k)

theorem runSeq (k : Kit c) (H z : Raw) (l : List Raw)
    (v : Eqv c (value H l z ⋄ value H l z) (.k ⋄ value H l z)) :
    Eqv c (seq k H l ⋄ z) (value H l z) := by
  induction l generalizing z with
  | nil => exact .refl _
  | cons f l ih =>
    rw [seq,value]
    rw [value] at v
    apply (k.fire _ _ _).trans
    apply (SingleMachine.push (k.fire _ _ _) _).trans
    apply (SingleMachine.push (SingleMachine.push (arg (G k) (ih _ v)) _) _).trans
    exact give k v

theorem complete (d : Form) (ok : SingleCopy.allowed d) (size : d.rest = [])
    (k : Kit (row d)) (H L : Raw) (l : List Raw)
    (o : SingleMachine.pure (program k H L l))
    (v : Eqv (row d) (value H l F ⋄ value H l F) (.k ⋄ value H l F))
    (w : Eqv (row d) (L ⋄ value H l F ⋄ (F ⋄ F) ⋄ X ⋄ X) F) :
    Complete (basis (row d)) := by
  apply (SingleCriterion.trace d).mpr
  rw [size]
  refine ⟨ok,program k H L l,SingleMachine.closed o,?_⟩
  have s := (k.fire (seq k H l) L F).trans
    (SingleMachine.push (arg L (runSeq k H F l v)) (F ⋄ F))
  exact bare ((SingleMachine.push (SingleMachine.push s X) X).trans w)

def pad : Nat → Raw → Raw
  | 0,x => x
  | i+1,x => .k ⋄ pad i x

end FrontierResearch.SingleStaged

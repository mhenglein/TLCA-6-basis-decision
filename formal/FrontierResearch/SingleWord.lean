import FrontierResearch.SingleNetwork
import FrontierResearch.SingleShape

/-! Read L and D from the innermost application outwards. The letters act by a v and v a. Optional lists on either side are arbitrary one-variable trees. -/
namespace FrontierResearch.SingleWord
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleShape (Block dot)
open TriadRows (kr gr hole)
open SingleStation (Network)

inductive Word
  | start
  | L (w : Word)
  | D (w : Word)
  deriving DecidableEq

def fold (app : α → α → α) (a z : α) : Word → α
  | .start => app a z
  | .L w => app a (fold app a z w)
  | .D w => app (fold app a z w) a

def render (app : α → α → α) (a : α) : Block → α
  | .leaf _ => a
  | .fork p q => app (render app a p) (render app a q)

def write (x : Row) : List Block → Row
  | [] => x
  | q :: l => write (.fork x (render Body.fork kr q)) l

def rule (ps : List Block) (w : Word) (ts : List Block) : Row :=
  write (.fork (.fork (write gr ps) (fold Body.fork kr hole w)) kr) ts

def form (a z : Raw) := fold Raw.ap a z
def tree (a : Raw) := render Raw.ap a
def fill (a : Raw) (ts : List Block) := ts.map (tree a)

theorem rooted (a : Raw) (d : Block) : ∃ l, tree a d = stack a l := by
  induction d with
  | leaf => exact ⟨[],rfl⟩
  | fork p q u _ =>
    obtain ⟨l,e⟩ := u
    exact ⟨l++[tree a q],by rw [stack_append,← e]; rfl⟩

theorem plain (o : old a) (d : Block) : old (tree a d) := by
  induction d with
  | leaf => exact o
  | fork _ _ u v => exact ⟨u,v⟩

theorem oldFill (o : old a) (ts : List Block) : Every old (fill a ts) := by
  intro v h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  exact plain o _

theorem readTree (a b z : Raw) (d : Block) :
    run a b z (render Body.fork kr d) = tree a d := by
  unfold tree
  induction d with
  | leaf => rfl
  | fork _ _ u v => rw [render,run,render,u,v]

theorem readList (a b z : Raw) (p : Row) (l : List Block) :
    run a b z (write p l) = stack (run a b z p) (fill a l) := by
  induction l generalizing p with
  | nil => rfl
  | cons _ _ ih => rw [write,ih,run,readTree]; rfl

theorem read (a b z : Raw) (w : Word) : run a b z (fold Body.fork kr hole w) = form a z w := by
  unfold form
  induction w with
  | start => rfl
  | L _ u | D _ u => rw [fold,run,fold,u];rfl

theorem center (w : Word) (a z : Raw) : ∃ l, 1 ≤ List.length l ∧ form a z w = stack a l := by
  induction w with
  | start => exact ⟨[z],Nat.le_refl _,rfl⟩
  | L u _ => exact ⟨[form a z u],Nat.le_refl _,rfl⟩
  | D u ih =>
    obtain ⟨t,h,e⟩ := ih
    exact ⟨t ++ [a],by simp,by rw [stack_append,← e];rfl⟩

theorem mark (w : Word) (h : old a) : Store (a ⋄ X) (form a X w) := by
  induction w with
  | start => exact .source
  | L _ u => exact .ap (.plain h) u
  | D _ u => exact .ap u (.plain h)

def net (ps : List Block) (w : Word) (ts : List Block) : Network where
  c := rule ps w ts
  before a := fill a ps
  after a := fill a ts
  middle a z := form a z w
  k := ts.length
  length a := List.length_map _
  leading h := oldFill h _
  trailing h := oldFill h _
  marked h := mark w h
  rooted a := by
    intro x e
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp e
    exact rooted a d
  root := center w
  move a b z := by
    have m := Step.u (c := rule ps w ts) (a := a) (b := b) (z := z)
    rw [rule,readList,run,run,readList,read] at m
    exact m

end FrontierResearch.SingleWord

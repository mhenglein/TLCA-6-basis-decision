import FrontierResearch.Last1215Base

/-! A small stack machine for ordinary S,K, with distinct success
and failure markers. It succeeds only at the bare success marker.
Here Raw.u denotes S. The installed U appears only in the interpreter. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)

open SingleTrace SingleExtract
open SingleTimeBase (stuckK stuckU)
open SingleFollowHead (nu)

def sk : Row := .fork (.fork kr hole) (.fork gr hole)

def program : CL → Raw
  | .k => .k
  | .s => .u
  | .ap f x => program f ⋄ program x

inductive Wins : Raw → List Raw → Prop
  | ok : Wins X []
  | push {f x s} : Wins f (x::s) → Wins (f ⋄ x) s
  | take {a b s} : Wins a s → Wins .k (a::b::s)
  | split {f g x s} : Wins f (x::(g ⋄ x)::s) → Wins .u (f::g::x::s)

variable {p q : Raw} {l : List Raw} {n : Nat}

theorem trace (v : Wins p l) : Path sk (stack p l) X := by
  induction v with
  | ok => exact .done
  | push _ ih => exact ih
  | @take a b s _ ih => exact .more (stack_step (.k (p:=a) (q:=b)) s) ih
  | @split f g x s _ ih =>
    exact .more (stack_step (.u (a:=f) (b:=g) (z:=x)) s) ih

theorem stopped (h : End sk p n) (v : ∀ {q}, Step sk p q → False) : p = X := by
  cases h with
  | done => rfl
  | more s => exact (v s).elim

theorem mark {i : V 2} (h : End sk (stack (.name i) l) n) : Wins (.name i) l := by
  have s : SingleTrace.Neutral i (stack (.name i) l) l.length := by
    have lift {p : Raw} {d : Nat} (v : SingleTrace.Neutral i p d) (r : List Raw) :
        SingleTrace.Neutral i (stack p r) (d+r.length) := by
      induction r generalizing p d with
      | nil => exact v
      | cons a r ih =>
        rw [List.length_cons,show d+(r.length+1)=d+1+r.length by omega]
        exact ih (.arg v)
    rw [← Nat.zero_add l.length]
    exact lift .base _
  have e := stopped h (SingleProbe.neutral_stuck s)
  cases l with
  | nil => cases e; exact .ok
  | cons a l => exact (nonempty _ a l e).elim

theorem winsOfEnd (e : End sk (stack p l) n) : Wins p l := by
  induction n using Nat.strongRecOn generalizing p l with
  | ind n rec =>
    induction p generalizing l with
    | name => exact mark e
    | ap a b ih _ => exact .push (ih e)
    | k =>
      match l with
      | [] => cases stopped e (by intro q s;cases s)
      | [a] => cases stopped e stuckK
      | a::b::s =>
        obtain ⟨_,rfl,v⟩ := SingleExtract.remove (stack_step (.k (p:=a) (q:=b)) s) e
        exact .take (rec _ (by omega) v)
    | u =>
      match l with
      | [] => cases stopped e (by intro q s;cases s)
      | [a] => cases stopped e nu
      | [a,b] => cases stopped e stuckU
      | f::g::x::s =>
        obtain ⟨_,rfl,v⟩ := SingleExtract.remove (stack_step (.u (a:=f) (b:=g) (z:=x)) s) e
        exact .split (rec _ (by omega) (p:=f) (l:=x::(g ⋄ x)::s) v)

theorem machine : Wins p l ↔ Path sk (stack p l) X := by
  refine ⟨trace,fun h => ?_⟩
  obtain ⟨_,e⟩ := count h
  exact winsOfEnd e

def Accepts (m : CL) := Wins (program m) [F,X]

end FrontierResearch.Last1215

import FrontierResearch.SingleInnerDecode
import FrontierResearch.SingleInnerPath

/-! Any prefix of length n ≥ 2 can be programmed at total width 2n−1. -/
namespace FrontierResearch.SingleInnerPrefix
open T SingleWire SingleLength SingleList SingleInnerBase
open SingleShape (Block)
open SingleGrade (arg push)
variable {l : List Block} {x y a b : T 1} {i : Nat}

def At (s : Terms) (i : Nat) (z : T 1) :=
  ∃ u v : Terms, s=u++z::v ∧ u.length=i

def Plan (l : List Block) (v : Nat → T 1) (n : Nat) (a : T 1) :=
  Known l a ∧ ∀ x, ∃ s : Terms, s.length=2*n-1 ∧
    (∀ i, i<n → At s i (v i)) ∧ Conv (a ⬝ x) (app x s)

variable {v : Nat → T 1} {n : Nat}

def put (l : List Block) (a : T 1) := w l (k ⬝ a)

theorem oldPut (o : Known l a) : Known l (put l a) := oldw (old_ap (old_k _) o)

theorem write (l : List Block) (a x y : T 1) :
    Conv (put l a ⬝ x ⬝ y) (x ⬝ a ⬝ y) :=
  (fire l _ _ _).trans (push (arg _ (k_two _ _)) _)

theorem pair (o : ∀ i, Known l (v i)) :
    Plan l v 2 (W l (put l (v 0)) (put l (v 1))) := by
  refine ⟨known (oldPut (o 0)) (oldPut (o 1)),fun x =>
    ⟨[v 0,v 1,x],rfl,?_,?_⟩⟩
  · intro i h
    match i with
    | 0 => exact ⟨[],_,rfl,rfl⟩
    | 1 => exact ⟨[v 0],_,rfl,rfl⟩
    | i+2 => exfalso;omega
  exact (fire l _ _ _).trans ((write _ _ _ _).trans (push (write _ _ _ _) _))

theorem extend (h : Plan l (fun i => v (i+1)) (n+2) a) (o : Known l (v 0)) :
    Plan l v (n+3) (W l (put l (v 0)) a) := by
  refine ⟨known (oldPut o) h.1,fun x => ?_⟩
  obtain ⟨s,m,r,t⟩ := h.2 (put l (v 0) ⬝ x)
  refine ⟨v 0::(s++[x]),?_,?_,?_⟩
  · rw [List.length_cons,List.length_append,List.length_cons,List.length_nil];omega
  · intro i y
    cases i with
    | zero => exact ⟨[],_,rfl,rfl⟩
    | succ i =>
      obtain ⟨u,b,rfl,e⟩ := r i (by omega)
      exact ⟨v 0::u,b++[x],by simp [List.append_assoc],by rw [List.length_cons,e]⟩
  apply (fire l _ _ _).trans
  apply (push t x).trans
  rw [app,SingleList.append]
  cases s with
  | nil => rw [List.length_nil] at m;exfalso;omega
  | cons y s => exact push (lift (write _ _ _ y) s) x

theorem make (o : ∀ i, Known l (v i)) (n : Nat) : ∃ a, Plan l v (n+2) a := by
  induction n generalizing v with
  | zero => exact ⟨_,pair o⟩
  | succ n ih =>
    obtain ⟨a,h⟩ := ih (v := fun i => v (i+1)) (fun i => o _)
    exact ⟨_,extend h (o 0)⟩

theorem length (h : Plan l v n a) : Increases a (2*n-1) := by
  intro x
  obtain ⟨s,m,_,w⟩ := h.2 x
  rw [← m]
  exact before (count _ _) w

end FrontierResearch.SingleInnerPrefix

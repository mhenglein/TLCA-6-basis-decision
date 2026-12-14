import FrontierResearch.SingleGain

/-! Evaluate a finite stack with the leftmost operand first. In
particular, an appender has a fixed list independent of its input. -/
namespace FrontierResearch.SingleList
open T SingleWire SingleLength
open SingleSeries (pad iter)
open SingleMany (rule call)
open LastBlock (basis)
abbrev Terms := List (T 1)

def app (p : T 1) : Terms → T 1
  | [] => p
  | a :: l => app (p ⬝ a) l

def blocks (l : Terms) : Nat → Terms
  | 0 => []
  | n+1 => blocks l n ++ l

def copies (a : T 1) (n : Nat) : Terms := List.replicate n a

def Writes (p : T 1) (s : Terms) := ∀ x, Conv (p ⬝ x) (app x s)

variable {x y z a b p : T 1} {s t : Terms}

theorem append (x : T 1) (s t : Terms) : app x (s ++ t) = app (app x s) t := by
  induction s generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem lift (h : Conv x y) (s : Terms) : Conv (app x s) (app y s) := by
  induction s generalizing x y with
  | nil => exact h
  | cons _ _ ih => exact ih (.ap h (.refl _))

theorem take (h : Conv x (app y s)) (t : Terms) :
    Conv (app x t) (app y (s ++ t)) := by
  rw [append]
  exact lift h _

theorem count (x : T 1) (s : Terms) : Added x s.length (app x s) := by
  induction s generalizing x with
  | nil => exact .same (.refl _)
  | cons a s ih =>
    rw [List.length_cons,Nat.add_comm]
    exact merge (.push (.same (.refl _)) (.refl _)) (ih (x ⬝ a))

theorem unpack (a : Added x n z) : ∃ s : Terms, s.length = n ∧ Conv z (app x s) := by
  induction a with
  | same h => exact ⟨[],rfl,h⟩
  | @push i y z u _ g ih =>
    obtain ⟨s,e,h⟩ := ih
    exact ⟨s ++ [u],by simp [e],by rw [append]; exact g.trans (.ap h (.refl _))⟩

theorem act {n k : Nat} (h : ∀ x s, List.length s = n → Added x k (app (p ⬝ x) s)) :
    SingleNet.Action p n k := by
  intro x z t
  obtain ⟨s,e,v⟩ := unpack t
  exact before (h x s e) v

theorem erase (x : T 1) (s : Terms) (h : s.length = d) : Conv (app (pad d x) s) x := by
  subst d
  exact SingleTail.finish (count _ _)

theorem skip (x : T 1) (h : s.length = d) (t : Terms) :
    Conv (app (pad d x) (s ++ t)) (app x t) := by
  rw [append]
  exact lift (erase _ _ h) _

theorem first (a : T 1) (k : Nat) : copies a (k+1) = a :: copies a k :=
  List.replicate_succ

theorem final (a : T 1) (k : Nat) : copies a (k+1) = copies a k ++ [a] :=
  List.replicate_succ'

theorem split (a : T 1) (i j : Nat) : copies a (i+j) = copies a i ++ copies a j := by
  induction j with
  | zero => simp [copies]
  | succ j ih => rw [Nat.add_succ,final,ih,final a j,List.append_assoc]

theorem size (a : T 1) (n : Nat) : (copies a n).length = n := List.length_replicate

theorem repeated (x a : T 1) (i : Nat) : app x (copies a i) = SingleSeries.list x a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [final,append,ih]
    rfl

theorem width (s : Terms) (n : Nat) : (blocks s n).length = n*s.length := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [blocks,List.length_append,ih,Nat.succ_mul]

theorem front (s : Terms) (n : Nat) : blocks s (n+1) = s ++ blocks s n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih => rw [blocks,ih,List.append_assoc,← ih]; rfl

theorem times (w : Writes a s) (j : Nat) (x : T 1) :
    Conv (iter a x j) (app x (blocks s j)) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    rw [blocks,append]
    exact (w _).trans (lift ih _)

theorem step (m j r : Nat) (a b x : T 1) :
    Conv (u (rule m j r) ⬝ a ⬝ b ⬝ x)
      (app b (copies a m ++ iter a x j :: copies a (r+1))) := by
  rw [append,app,repeated,repeated]
  exact SingleMany.act _ _ _ _ _ _

theorem run (m j r : Nat) (a b x : T 1) :
    Conv (call m j r a b ⬝ x) (app (b ⬝ iter a x j) (copies a (r+1))) := by
  rw [repeated]
  exact SingleMany.run _ _ _ _ _ _

theorem pair (m j r : Nat) (wa : Writes a s) (wb : Writes b t) :
    Writes (call m j r a b) (blocks s j ++ t ++ copies a (r+1)) := by
  intro x
  rw [append,append]
  exact (run _ _ _ _ _ _).trans (lift ((wb _).trans (lift (times wa _ _) _)) _)

end FrontierResearch.SingleList

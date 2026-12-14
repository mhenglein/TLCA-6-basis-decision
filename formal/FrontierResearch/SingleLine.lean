import FrontierResearch.SingleList

/-! A chain applies each operator J times, then gives the receiver
the result and r copies of each operator in reverse block order. -/
namespace FrontierResearch.SingleLine
open T SingleWire SingleList
open SingleSeries (pad iter)
open SingleMany (rule call)
open LastBlock (basis)
open TriadRows (Row)

def chain (m j r : Nat) (p : T 1) : Terms → T 1
  | [] => p
  | a :: s => call m j r a (chain m j r p s)

def send (j : Nat) : Terms → T 1 → T 1
  | [], x => x
  | a :: s, x => send j s (iter a x j)

def controls (r : Nat) : Terms → Terms
  | [] => []
  | a :: s => controls r s ++ copies a r

def Valid (c : Row) (s : Terms) := ∀ t ∈ s, Old c t

variable {p a x : T 1} {s t : Terms} {c : Row}

theorem known (h : Old (rule m j r) p) (g : Valid (rule m j r) s) :
    Old (rule m j r) (chain m j r p s) := by
  induction s with
  | nil => exact h
  | cons _ _ ih =>
    exact SingleMany.old_call (g _ (.head _)) (ih fun a e => g a (.tail _ e))

theorem run (m j r : Nat) (p : T 1) (s : Terms) (x : T 1) :
    Conv (chain m j r p s ⬝ x) (app (p ⬝ send j s x) (controls (r+1) s)) := by
  induction s generalizing x with
  | nil => exact .refl _
  | cons a s ih =>
    rw [chain,send,controls,append]
    exact (SingleList.run _ _ _ _ _ _).trans (lift (ih _) _)

theorem forward (j : Nat) (s t : Terms) (x : T 1) :
    send j (s ++ t) x = send j t (send j s x) := by
  induction s generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem reverse (r : Nat) (s t : Terms) :
    controls r (s ++ t) = controls r t ++ controls r s := by
  induction s with
  | nil => simp [controls]
  | cons a s ih => rw [List.cons_append,controls,ih,List.append_assoc,controls]

theorem pads (j d : Nat) (x : T 1) : send j (copies k d) x = pad (j*d) x := by
  induction d generalizing x with
  | zero => rw [Nat.mul_zero]; rfl
  | succ k ih =>
    rw [first,send,ih,Nat.mul_succ,SingleLength.pad_add]
    rfl

theorem repeats (r : Nat) (a : T 1) (i : Nat) :
    controls r (copies a i) = copies a (i*r) := by
  induction i with
  | zero => rw [Nat.zero_mul]; rfl
  | succ i ih => rw [first,controls,ih,Nat.succ_mul,SingleList.split]

theorem power_add (p x : T 1) (i j : Nat) :
    iter p x (i+j) = iter p (iter p x j) i := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add,SingleSeries.iter_succ,ih]; rfl

theorem sufficient {n k : Nat} (h : Old (rule m (j+1) (r+1)) p) (v : SingleNet.Action p n k)
    (l : r+2 < n-k) : Complete (basis (rule m (j+1) (r+1))) := by
  have big := Nat.le_trans l (Nat.le_trans (Nat.le_of_eq (Nat.one_mul (n-k)).symm)
    (Nat.mul_le_mul_right (n-k) (Nat.succ_pos j)))
  obtain ⟨d,g,t⟩ := SinglePump.deepen (SingleGain.firstKit m (j+1) (r+1))
    (Nat.succ_pos _) h v big (r+3)
  apply SingleProject.wider _ t
  exact Nat.le_trans g (Nat.le_trans (Nat.le_of_eq (Nat.one_mul d).symm)
    (Nat.mul_le_mul_right d (Nat.succ_pos j)))

end FrontierResearch.SingleLine

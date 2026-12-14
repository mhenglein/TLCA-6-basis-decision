import FrontierResearch.SingleExtract

/-! Small positive certificates by definitional equality. Fuel bounds
only this evaluation and certifies no negative outcome. -/
namespace FrontierResearch.SingleEval
open SingleTrace SingleExtract
open TriadRows (Row)

def closed : Raw → Bool
  | .name _ => false
  | .k | .u => true
  | p ⋄ q => closed p && closed q

theorem clean (h : closed p) : SingleStore.closed p := by
  induction p with
  | name => contradiction
  | k | u => trivial
  | ap a b x y =>
    simp only [closed,Bool.and_eq_true] at h
    exact ⟨x h.1,y h.2⟩

def eval (c : Row) : Nat → Raw → List Raw → Raw
  | 0, p, s => stack p s
  | i+1, p ⋄ q, s => eval c i p (q :: s)
  | i+1, .k, a :: _ :: s => eval c i a s
  | i+1, .u, a :: b :: z :: s => eval c i (run a b z c) s
  | _+1, p, s => stack p s

theorem sound (c : Row) (i : Nat) (p : Raw) (s : List Raw) :
    Path c (stack p s) (eval c i p s) := by
  induction i generalizing p s with
  | zero => exact .done
  | succ i ih =>
    match p,s with
    | p ⋄ q,s => exact ih p (q :: s)
    | .k,a :: b :: s => exact .more (stack_step .k s) (ih a s)
    | .u,a :: b :: z :: s => exact .more (stack_step .u s) (ih _ s)
    | .k,[] | .k,[_] | .u,[] | .u,[_] | .u,[_,_] | .name _,_ => exact .done

theorem test (c : Row) (p : Raw) (i d : Nat) (o : closed p)
    (h : eval c i (SingleHead.add (p ⋄ F) d) [] = F) : SingleProbe.Test c d := by
  have a := sound c i (SingleHead.add (p ⋄ F) d) []
  rw [h] at a
  exact ⟨p,clean o,a⟩

end FrontierResearch.SingleEval

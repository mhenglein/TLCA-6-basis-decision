import FrontierResearch.SingleTimeTest

/-! Short raw computations suffice for compositional closed β certificates. -/
namespace FrontierResearch.SingleMachine
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

variable {c : Row} {p q t : Raw} {e : List Raw}

def tick (c : Row) : Raw × List Raw → Raw × List Raw
  | (p ⋄ q,e) => (p,q::e)
  | (.k,p::_::e) => (p,e)
  | (.u,a::b::t::e) => (run a b t c,e)
  | s => s

def steps (c : Row) : Nat → Raw × List Raw → Raw × List Raw
  | 0,s => s
  | n+1,s => steps c n (tick c s)

def term (s : Raw × List Raw) := stack s.1 s.2

theorem step (c : Row) (s : Raw × List Raw) : Path c (term s) (term (tick c s)) := by
  match s with
  | (p ⋄ q,_) => exact .done
  | (.k,_::_::e) => exact .more (stack_step .k e) .done
  | (.u,_::_::_::e) => exact .more (stack_step .u e) .done
  | (.name _,_) | (.k,[]) | (.k,[_]) | (.u,[]) | (.u,[_]) | (.u,[_,_]) => exact .done

theorem reach (c : Row) (n : Nat) (s : Raw × List Raw) :
    Path c (term s) (term (steps c n s)) := by
  induction n generalizing s with
  | zero => exact .done
  | succ n ih => exact SingleArity.trans (step c s) (ih _)

abbrev Eqv (c : Row) (p q : Raw) := Conv (interp c p) (interp c q)

theorem meaning (h : Path c p q) : Eqv c p q := by
  induction h with
  | done => exact .refl _
  | more s _ ih => exact (SingleLive.equation s).trans ih

theorem check (c : Row) (n : Nat) (p q : Raw)
    (h : term (steps c n (p,[])) = q) : Eqv c p q := by
  subst q
  exact meaning (reach c n (p,[]))

theorem arg (p : Raw) (h : Eqv c q t) : Eqv c (p ⋄ q) (p ⋄ t) := Conv.ap (.refl _) h
theorem push (h : Eqv c p q) (t : Raw) : Eqv c (p ⋄ t) (q ⋄ t) := Conv.ap h (.refl _)

def pure : Raw → Bool
  | .name _ => false
  | .k | .u => true
  | p ⋄ q => pure p && pure q

theorem closed (h : pure p) : SingleStore.closed p := by
  induction p with
  | name => contradiction
  | k | u => trivial
  | ap _ _ v w => rw [pure,Bool.and_eq_true] at h;exact ⟨v h.1,w h.2⟩

end FrontierResearch.SingleMachine

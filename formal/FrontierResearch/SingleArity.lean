import FrontierResearch.SingleLoss
import FrontierResearch.SingleVisible

/-! For V t b x = b (t x) (x x), firing K and V can remove at most
one external operand before reaching the selected inert head. -/
namespace FrontierResearch.SingleArity
open SingleTrace SinglePass SingleExtract SingleStack
open SingleThree (remaining)
open LastBlock (basis)

theorem trans (v : Path c p q) (w : Path c q r) : Path c p r := by
  induction v with
  | done => exact w
  | more a _ ih => exact .more a (ih w)

theorem replay (v : Pass p t e r n) : Path remaining (stack (p ⋄ t) e) (stack t r) := by
  induction v with
  | step m _ ih => exact .more (stack_step (.left m) _) ih
  | k => exact .more (stack_step .k _) .done
  | u _ ih => exact .more (stack_step .u _) ih
  | one => exact .more (stack_step .u _) .done
  | inner _ _ a b => exact .more (stack_step .u _) (trans a b)
  | first _ ih => exact .more (stack_step .u _) ih
  | second _ _ a b => exact .more (stack_step .u _) (trans a b)

theorem agree (u : Path c p a) (v : Path c p b) (f : startsX a) (g : startsX b) :
    a = b := by
  induction u with
  | done => exact SingleVisible.stuck_eq v f
  | more m _ ih =>
    cases v with
    | done => exact (stuck m g).elim
    | more v h => cases SingleSuffix.unique m v; exact ih h f

def arity : Raw → Nat
  | p ⋄ _ => arity p + 1
  | _ => 0

theorem shape (e : List Raw) (p : Raw) : arity (stack p e) = arity p + e.length := by
  induction e generalizing p with
  | nil => rfl
  | cons h t ih =>
    rw [stack,ih,arity,List.length_cons]
    omega

theorem inside (h : Active (stack p e) l n) (a : Every old e) : Active p (e ++ l) n := by
  induction e generalizing p with
  | nil => exact h
  | cons x e ih =>
    rcases SinglePass.split (ih h (pop a).2) with v | ⟨_,_,_,_,_,t⟩
    · exact v
    exact (from_inside t (pop a).1).elim

theorem target (r l : List Raw) : Active (stack X r) l 0 := by
  have go {p : Raw} (a : Active p (r ++ l) 0) : Active (stack p r) l 0 := by
    induction r generalizing p with
    | nil => exact a
    | cons t r ih => exact ih (.left a)
  exact go .hit

theorem source (v : Path remaining p (stack X r)) : ∃ n, Active p [] n := by
  generalize h : stack X r = q at v
  induction v with
  | done => cases h; exact ⟨_,target _ _⟩
  | more a _ ih =>
    obtain ⟨_,b⟩ := ih h
    exact ⟨_,SinglePass.push a b⟩

theorem bound (v : Path remaining (stack (p ⋄ X) e) (stack X r))
    (h : old p) (w : Every old e) : e.length ≤ r.length+1 := by
  obtain ⟨_,a⟩ := source v
  have u := inside a w
  rw [List.append_nil] at u
  rcases SinglePass.split u with b | ⟨l,_,_,_,g,t⟩
  · exact (from_inside b h).elim
  have eq := congrArg arity (agree (replay g) v (remains _ rfl) (remains _ rfl))
  rw [shape,shape] at eq
  have q := SingleLoss.bound g t
  omega

theorem blocked : ¬ Complete (basis remaining) := by
  intro h
  obtain ⟨p,o,s⟩ := SingleVisible.need h
  have f : old F := fun h => nomatch h
  have q := bound (p := p) (e := [F,F]) (r := []) (s F F) o
    (SingleExtract.push f (SingleExtract.push f (nil _)))
  exact Nat.not_succ_le_self _ q

theorem three (o : SingleShape.once c) (v : SingleDecision.copies c = 3) :
    Complete (basis c) ↔ ∃ i ps qs r, c = SingleRetract.row i ps qs r := by
  rw [SingleThree.reduce o v]
  exact ⟨fun h => h.resolve_right (fun t => blocked t.2),Or.inl⟩

end FrontierResearch.SingleArity

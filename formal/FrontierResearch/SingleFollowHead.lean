import FrontierResearch.SingleFollow

/-! A K-headed term cannot pass its next argument. Completeness forces a pass of gain two. -/
namespace FrontierResearch.SingleFollowHead
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow

variable {hgt : Nat} {c d : Row} {a b p q t z : Raw} {e r s l : List Raw} {n m : Nat}

theorem nu (h : Step c (.u ⋄ a) q) : False := by
  cases h with | left s => cases s

theorem needed (h : Step c p q) (g : Pass c p t e r n) :
    ∃ i, n = i+1 ∧ Pass c q t e r i := by
  cases g with
  | step a b => cases SingleSuffix.unique h a; exact ⟨_,rfl,b⟩
  | k | u => cases h
  | one => exact (nu h).elim
  | two => cases h with | left s => exact (nu s).elim

def headK (c : Row) (p : Raw) := ∃ q, Path c p (.k ⋄ q)

theorem excludes (h : headK c p) (g : Pass c p t e r n) : False := by
  obtain ⟨q,v⟩ := h
  generalize hx : Raw.k ⋄ q = x at v
  induction v generalizing n with
  | done =>
    cases hx
    cases g with | step s _ => cases s with | left t => cases t
  | more s _ ih =>
    obtain ⟨_,_,m⟩ := needed s g
    exact ih m hx

theorem inside (h : Active c hgt (stack p e) l n) (a : Every old e) : Active c hgt p (e ++ l) n := by
  induction e generalizing p with
  | nil => exact h
  | cons x e ih =>
    rcases parts (ih h (pop a).2) with v | ⟨_,_,_,_,_,t⟩
    · exact v
    exact (from_inside t (pop a).1).elim

theorem target (c : Row) (r : List Raw) : Active c r.length (stack X r) [] 0 := by
  have go {p : Raw} {l : List Raw} (a : Active c r.length p l 0) :
      Active c r.length (stack p l) [] 0 := by
    induction l generalizing p with
    | nil => exact a
    | cons t r ih => exact ih (.left a)
  exact go (.hit rfl)

theorem source (v : Path c p (stack X r)) : ∃ n, Active c r.length p [] n := by
  generalize h : stack X r = q at v
  induction v with
  | done => cases h; exact ⟨_,target _ _⟩
  | more a _ ih =>
    obtain ⟨_,b⟩ := ih h
    exact ⟨_,SingleFollow.push a b⟩

theorem extract (v : Path c (stack (p ⋄ X) e) (stack X r))
    (h : old p) (w : Every old e) : ∃ l n, Pass c p X e l n ∧ l.length=r.length := by
  obtain ⟨_,a⟩ := source v
  have u := inside a w
  rw [List.append_nil] at u
  rcases parts u with b | ⟨l,_,_,_,g,t⟩
  · exact (from_inside b h).elim
  cases t with | hit ht => exact ⟨_,_,g,ht⟩

theorem obstruction (h : Complete (LastBlock.basis c)) :
    ∃ p n, old p ∧ Pass c p X [F,F] [] n := by
  obtain ⟨p,o,s⟩ := SingleVisible.need h
  have f : old F := fun h => nomatch h
  obtain ⟨l,n,g,u⟩ := extract (p := p) (e := [F,F]) (r := []) (s F F) o
    (SingleExtract.push f (SingleExtract.push f (nil _)))
  cases List.length_eq_zero_iff.mp u
  exact ⟨_,_,o,g⟩

end FrontierResearch.SingleFollowHead

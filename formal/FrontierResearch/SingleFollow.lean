import FrontierResearch.SingleInnerDecision
import FrontierResearch.SingleArity

/-! Origin of an exposed free name for any ternary body and arbitrary initial stacks. -/
namespace FrontierResearch.SingleFollow
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

abbrev fst : V 3 := some (some none)
abbrev snd : V 3 := some none
abbrev thd : V 3 := none

/- The stack lists the next operand first. A pass stops before the
selected copy of t is inspected. The final index counts grouped calls. -/
mutual
  inductive Pass (c : Row) : Raw → Raw → List Raw → List Raw → Nat → Prop
    | step {p q t e r n} : Step c p q → Pass c q t e r n → Pass c p t e r (n+1)
    | k {t y e} : Pass c .k t (y::e) e 1
    | u {t b z e r n} : Walk c t b z c fst e r n →
        Pass c .u t (b::z::e) r (n+1)
    | one {a t z e r n} : Walk c a t z c snd e r n →
        Pass c (.u ⋄ a) t (z::e) r (n+1)
    | two {a b t e r n} : Walk c a b t c thd e r n →
        Pass c (.u ⋄ a ⋄ b) t e r (n+1)

  inductive Walk (c : Row) : Raw → Raw → Raw → Row → V 3 →
      List Raw → List Raw → Nat → Prop
    | here {a b z i e} : Walk c a b z (.leaf i) i e e 0
    | left {a b z d f i e r n} : Walk c a b z d i (run a b z f::e) r n →
        Walk c a b z (.fork d f) i e r n
    | right {a b z d f i e s r n m} :
        Pass c (run a b z d) (run a b z f) e s n → Walk c a b z f i s r m →
        Walk c a b z (.fork d f) i e r (n+m)
end

/-- Only an occurrence in the first term can supply the final head X.
Additional occurrences in the stack may participate in the computation. -/
inductive Active (c : Row) (hgt : Nat) : Raw → List Raw → Nat → Prop
  | hit {e : List Raw} : e.length=hgt → Active c hgt X e 0
  | left {p t e n} : Active c hgt p (t::e) n → Active c hgt (p ⋄ t) e n
  | right {p t e r n m} : Pass c p t e r n → Active c hgt t r m → Active c hgt (p ⋄ t) e (n+m)

variable {hgt : Nat} {c d : Row} {a b p q t z x : Raw} {e r s l : List Raw} {n m : Nat}

theorem parts (h : Active c hgt (p ⋄ t) e n) :
    Active c hgt p (t::e) n ∨ ∃ r i j, n=i+j ∧ Pass c p t e r i ∧ Active c hgt t r j := by
  cases h with
  | left v => exact .inl v
  | right a b => exact .inr ⟨_,_,_,rfl,a,b⟩

theorem trace (h : Active c hgt (run a b z d) e n) :
    ∃ i r u v, n=u+v ∧ Walk c a b z d i e r u ∧ Active c hgt (assign a b z i) r v := by
  induction d generalizing e n with
  | leaf i => exact ⟨i,e,0,n,(Nat.zero_add _).symm,.here,h⟩
  | fork _ _ f g =>
    rcases parts h with x|⟨l,k,m,rfl,p,t⟩
    · obtain ⟨i,r,u,v,rfl,w,y⟩ := f x
      exact ⟨_,_,_,_,rfl,.left w,y⟩
    obtain ⟨i,r,u,v,rfl,w,y⟩ := g t
    exact ⟨_,_,_,_,(Nat.add_assoc _ _ _).symm,.right p w,y⟩

theorem along (h : Walk c a b z d i e r n) (v : Active c hgt (assign a b z i) r m) :
    Active c hgt (run a b z d) e (n+m) := by
  induction d generalizing e n with
  | leaf => cases h;rw [Nat.zero_add];exact v
  | fork _ _ f g =>
    cases h with
    | left h => exact .left (f h)
    | right p h => rw [Nat.add_assoc]; exact .right p (g h)

theorem push (v : Step c p q) (h : Active c hgt q e n) : Active c hgt p e (n+1) := by
  induction v generalizing e n with
  | k =>
    rw [Nat.add_comm]
    exact .left (.right .k h)
  | u =>
    obtain ⟨i,r,u,v,rfl,w,y⟩ := trace h
    rw [Nat.add_right_comm]
    match i with
    | none => exact .right (.two w) y
    | some none => exact .left (.right (.one w) y)
    | some (some none) => exact .left (.left (.right (.u w) y))
  | left v ih =>
    rcases parts h with a|⟨_,_,_,rfl,p,t⟩
    · exact .left (ih a)
    rw [Nat.add_right_comm]
    exact .right (.step v p) t

theorem from_inside (h : Active c hgt p e n) (v : old p) : False := by
  induction h with
  | hit _ => exact v rfl
  | left _ ih => exact ih v.1
  | right _ _ ih => exact ih v.2

end FrontierResearch.SingleFollow

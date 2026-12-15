import FrontierResearch.SingleLinked1215Neutral

/-! Shape of the activation following a first contact. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}
variable {B : Raw} {D : List Raw}


/-- A minimal contact can stop with a unary U on a unary head,
or with one more argument. In the latter case retain both ordinary
certificates and the actual neutral pass on its input. -/
inductive Remainder (B : Raw) (D : List Raw) : Raw → List Raw → Nat → Prop
  | bare {v : Raw} {e s : List Raw} {i j m : Nat} :
      Pass rule .u v e s i → e.length=s.length → Band B D v [] s j →
      On rule B D m → Remainder B D (.u ⋄ v) e (i+j)
  | one {v y : Raw} {e s : List Raw} {i j m : Nat} :
      Pass rule .u v (R y::e) s i → (R y::e).length=s.length →
      Band B D v [R y] s j → On rule B D m →
      Remainder B D (.u ⋄ v ⋄ R y) e (i+j)

inductive Pulse (B : Raw) (D : List Raw) : Raw → List Raw → Nat → Prop
  | regular {p : Raw} {e : List Raw} {i : Nat} :
      Tier p e i → Pulse B D p e i
  | special {p : Raw} {e : List Raw} {i : Nat} :
      Remainder B D p e i → Pulse B D p e i
  | step {p q : Raw} {e : List Raw} {i : Nat} :
      Step rule p q → Pulse B D q e i → Pulse B D p e (i+1)
  | inner {a b z : Raw} {e s : List Raw} {i j : Nat} :
      Pass rule b (a ⋄ z) (R z::e) s i → e.length=s.length →
      Pulse B D a (z::s) j → Pulse B D (.u ⋄ a ⋄ b) (z::e) (i+j+1)

theorem pulseAct (g : Pulse B D p e n) : ∃ m, On rule p e m := by
  induction g with
  | regular h => exact tierOn h
  | special h =>
    cases h with
    | bare u _ v d => exact ⟨_,.right u (bandOn v d)⟩
    | one u _ v d => exact ⟨_,.left (.right u (bandOn v d))⟩
  | step d _ ih =>
    obtain ⟨_,u⟩ := ih
    exact ⟨_,SingleFollow.push d u⟩
  | inner f _ _ ih =>
    obtain ⟨_,u⟩ := ih
    exact ⟨_,.left (.right (.u (.left (.right f (.left .here)))) u)⟩

theorem pulseStem (g : Pulse B D p e n) : Stem p := by
  induction g with
  | regular h =>
    obtain ⟨_,_,_,_,_,v,_⟩ := h
    exact peakStem v
  | special h =>
    cases h with
    | bare => exact .u
    | one _ _ v d =>
      obtain ⟨_,_,_,_,_,p,_⟩ := bandPeak v d
      exact .pair (peakStem p)
  | step d _ ih => exact .step d ih
  | inner _ _ _ ih => exact .pair ih

/-- No blocked last argument here. In its place propagate the
structure of the term after the retained arguments have been applied. -/
theorem paidPrefix (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Extra N)
    (le : i+j≤N) (u : Peak y p (z::(l ++ e)) s i) (v : Pending B D l y s j) :
    ∃ r, s=l ++ r ∧ (Pulse B D (stack y l) r j → Pulse B D (stack (p ⋄ z) l) e (i+j)) := by
  induction i using Nat.strongRecOn generalizing p y z l e s j with
  | ind i ih =>
    generalize shape : l ++ e = ls at u
    cases u with
    | step d g =>
      subst ls
      obtain ⟨_,eq,f⟩ := ih _ (by omega) (by omega) g v
      rw [Nat.add_right_comm]
      exact ⟨_,eq,fun x => .step (stack_step (.left d) _) (f x)⟩
    | k =>
      cases shape
      rw [Nat.add_comm]
      exact ⟨_,rfl,fun x => .step (stack_step .k _) x⟩
    | @u _ _ a' _ _ _ f h =>
      cases l with
      | nil =>
        cases shape
        rw [Nat.add_right_comm]
        exact ⟨_,rfl,fun x => .inner f h.symm x⟩
      | cons x l =>
        cases shape
        obtain ⟨_,a⟩ := pendingOn v
        have b := (peaks no free).1 (by omega) f (.left a) (by rw [List.length_cons,h])
        obtain ⟨_,eq,g⟩ := ih _ (by omega) (by omega) b (.applied v)
        rw [Nat.add_right_comm]
        exact ⟨_,congrArg (List.cons a') eq,fun x => .step (stack_step fire _) (g x)⟩
    | @pair _ d b _ _ mid _ f h g len c =>
      subst ls
      have next := Pending.prepaid c v
      obtain ⟨_,a⟩ := pendingOn next
      have up := (peaks no free).1 (by omega) g a (by rw [List.length_cons,len])
      obtain ⟨_,eq₀,upper⟩ := ih _ (by omega) (by omega) up next
      rw [eq₀] at c
      obtain ⟨_,eq,lower⟩ := ih h (by omega) (by omega) c v
      rw [Nat.add_right_comm, Nat.add_assoc f h j]
      exact ⟨_,eq,fun x => .step (stack_step fire _) (upper (lower x))⟩
    | lift g f =>
      have := peakCost g
      have eq := emptyTail quiet (by omega) f v
      subst l ls
      refine ⟨_,rfl,?_⟩
      intro pulse
      obtain ⟨_,a⟩ := pendingOn v
      obtain ⟨_,_,_,sh⟩ := shift no (by omega) (stemGuard (pulseStem pulse)) f a
      have := sh.price
      have b := exitActive sh.exit a
      have top := (peaks no free).1 (by omega) sh.pass b sh.gain
      have join := (peaks no free).2 (by omega) g top b
      exact .regular ⟨_,_,_,_,by omega,join,b⟩

end FrontierResearch.SingleLinked1215

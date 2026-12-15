import SingleLinked1215Pivot

/-! Cancellation in front of a blocked operand at arbitrary depth. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- The top of an additional layer may have head steps before it
acts as the primitive. The same lists work at the primitive. -/
def Model (v y : Raw) (e s : List Raw) (n : Nat) :=
  ∃ f k, (f=.k ∨ f=.u) ∧ Path rule v (f ⋄ y) ∧ k≤n ∧ Pass rule f y e s k

theorem modeled (h : Canon p y e s n) : Model (p ⋄ y) y e s n := by
  obtain ⟨_,_,op,d,c,g⟩ := h
  exact ⟨_,_,op,d _,c,g⟩

theorem modelHead (h : Model v y e s n) :
    Path rule v (.k ⋄ y) ∨ Path rule v (.u ⋄ y) := by
  obtain ⟨_,_,eq,d,_⟩ := h
  rcases eq with rfl|rfl
  · exact .inl d
  exact .inr d

/-- The bottom has a unary head on t. Each further layer has
an actual primitive model. The list records the triples pushed in
forming the layers, separately from the lists of their passages. -/
inductive Band (t : Raw) (r : List Raw) : Raw → List Raw → List Raw → Nat → Prop
  | one {v : Raw} {s : List Raw} {i : Nat} :
      Peak t v s r i → (Path rule v (.k ⋄ t) ∨ Path rule v (.u ⋄ t)) →
      Band t r v [] s i
  | add {v y : Raw} {s l u : List Raw} {i j : Nat} :
      Peak y v s u i → Model v y s u i →
      Band t r y l u j → Band t r v (R y::l) s (i+j)

theorem bandOn (g : Band t r p l s n) (h : On rule t r m) : On rule p s (n+m) := by
  induction g with
  | one v => exact summit v h
  | add v _ _ ih => rw [Nat.add_assoc];exact summit v ih

theorem bandUnary (g : Band t r p l s n) :
    ∃ z, (Path rule p (.k ⋄ z) ∨ Path rule p (.u ⋄ z)) ∧
      (∀ {m}, On rule t r m → Live rule z) := by
  cases g with
  | one _ v => exact ⟨_,v,fun h => ⟨_,_,h⟩⟩
  | add _ c y => exact ⟨_,modelHead c,fun h => ⟨_,_,bandOn y h⟩⟩

theorem bandPeak (g : Band t r p l s n) (h : On rule t r m) : Tier p s n := by
  cases g with
  | one u => exact ⟨_,_,_,_,by omega,u,h⟩
  | add u _ y => exact ⟨_,_,_,_,by omega,u,bandOn y h⟩

/-- A single neutral pass followed by a band. Applying the next
argument spends one unit. A maximal prefix whose first argument
has already been applied costs one unit and also gives one back.
The index retains the ordered prefix that can still be supplied. -/
inductive Pending : List Raw → Raw → List Raw → Nat → Prop
  | neutral {p v t : Raw} {e s r l : List Raw} {i j m : Nat} :
      Pass rule p v e s i → e.length=s.length → Band t r v l s j →
      On rule t r m → Pending l (p ⋄ v) e (i+j)
  | applied {p z : Raw} {e l : List Raw} {j : Nat} :
      Pending (z::l) p (z::e) j → Pending l (p ⋄ z) e j
  | prepaid {p z y : Raw} {e s l : List Raw} {i j : Nat} :
      Peak y p (z::e) s i → Pending l y s j → Pending l (p ⋄ z) e (i+j)

theorem pendingOn (u : Pending l p e n) : ∃ m, On rule p e m := by
  induction u with
  | neutral v _ g a => exact ⟨_,.right v (bandOn g a)⟩
  | applied _ ih =>
    obtain ⟨_,a⟩ := ih
    exact ⟨_,.left a⟩
  | prepaid g _ ih =>
    obtain ⟨_,a⟩ := ih
    exact ⟨_,.left (summit g a)⟩

def Contact (N : Nat) :=
  ∃ l p e s i j, i+j<N ∧ EvenWalk p e s i ∧ Pending l p s j

theorem peakCost (u : Peak x p e s n) : 0<n := by
  induction u <;> omega

theorem cancelPrefix (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (le : i+j≤N) (u : Peak y p (z::(l ++ w::e)) s i)
    (v : Pending l y s j) (wall : Wall t w)
    (clear : ¬Wall t (stack (p ⋄ z) l ⋄ w)) :
    ∃ r, s=l ++ w::r ∧ Fold (stack y l ⋄ w) (stack (p ⋄ z) l ⋄ w) e r i := by
  induction i using Nat.strongRecOn generalizing p y z l e s j with
  | ind i ih =>
    generalize shape : l ++ w :: e = ls at u
    cases u with
    | step d g =>
      subst ls
      have st := Step.left (stack_step (.left d (r:=z)) l) (r:=w)
      obtain ⟨_,eq,f⟩ := ih _ (by omega) (by omega) g v (fun h => clear (.step st h))
      exact ⟨_,eq,.step st f⟩
    | k => cases shape;exact ⟨_,rfl,.step (.left (stack_step .k l)) .here⟩
    | @u _ _ a' _ _ _ f h =>
      obtain ⟨_,a⟩ := pendingOn v
      have b := (peaks no free).1 (by omega) f (.left a) (by rw [List.length_cons,h])
      cases l with
      | nil =>
        cases shape
        have g := (press no free (by omega) b (.left a) (Wall.arg wall)).resolve_left
          (fun bad => clear (.step fire bad))
        exact ⟨_,rfl,.step fire g⟩
      | cons x l =>
        cases shape
        have st := Step.left (stack_step (fire (a:=y) (b:=z) (t:=a')) l) (r:=w)
        obtain ⟨_,eq,g⟩ := ih _ (by omega) (by omega) b (.applied v)
          (fun bad => clear (.step st bad))
        exact ⟨_,congrArg (List.cons a') eq,.step st g⟩
    | @pair _ d b _ _ mid _ f h g len c =>
      subst ls
      have next := Pending.prepaid c v
      obtain ⟨_,a⟩ := pendingOn next
      have up := (peaks no free).1 (by omega) g a (by rw [List.length_cons,len])
      have st := Step.left (stack_step (fire (a:=d) (b:=b) (t:=z)) l) (r:=w)
      obtain ⟨_,eq₀,upper⟩ := ih _ (by omega) (by omega) up next
        (fun bad => clear (.step st bad))
      rw [eq₀] at c
      obtain ⟨_,eq,lower⟩ := ih h (by omega) (by omega) c v
        (fun bad => clear (.step st (foldWall upper bad)))
      exact ⟨_,eq,.step st (.join upper lower)⟩
    | lift g f =>
      have := peakCost g
      exact (quiet ⟨_,_,_,_,_,_,by omega,f,v⟩).elim

end FrontierResearch.SingleLinked1215

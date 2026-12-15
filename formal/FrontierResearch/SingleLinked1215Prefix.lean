import FrontierResearch.SingleLinked1215Pivot

/-! Cancellation in front of a blocked operand at arbitrary depth. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}
variable {B : Raw} {D : List Raw}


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
inductive Pending (B : Raw) (D : List Raw) : List Raw → Raw → List Raw → Nat → Prop
  | neutral {p v : Raw} {e s l : List Raw} {i j m : Nat} :
      Pass rule p v e s i → e.length=s.length → Band B D v l s j →
      On rule B D m → Pending B D l (p ⋄ v) e (i+j)
  | applied {p z : Raw} {e l : List Raw} {j : Nat} :
      Pending B D (z::l) p (z::e) j → Pending B D l (p ⋄ z) e j
  | prepaid {p z y : Raw} {e s l : List Raw} {i j : Nat} :
      Peak y p (z::e) s i → Pending B D l y s j → Pending B D l (p ⋄ z) e (i+j)

theorem pendingOn (u : Pending B D l p e n) : ∃ m, On rule p e m := by
  induction u with
  | neutral v _ g a => exact ⟨_,.right v (bandOn g a)⟩
  | applied _ ih =>
    obtain ⟨_,a⟩ := ih
    exact ⟨_,.left a⟩
  | prepaid g _ ih =>
    obtain ⟨_,a⟩ := ih
    exact ⟨_,.left (summit g a)⟩

def Contact (N : Nat) :=
  ∃ l p e s i j B D, i+j<N ∧ EvenWalk p e s i ∧ Pending B D l p s j

/-- One more activated peak after the bottom of the band, charged
to the same strict cutoff. -/
def Extra (N : Nat) :=
  ∃ l p e s i j B D k, i+j+k<N ∧ EvenWalk p e s i ∧ Pending B D l p s j ∧ Tier B D k

theorem noExtra (quiet : ¬Contact N) : ¬Extra N := by
  rintro ⟨_,_,_,_,_,_,_,_,_,cost,w,g,_⟩
  exact quiet ⟨_,_,_,_,_,_,_,_,by omega,w,g⟩

theorem cutBand {xs ys : List Raw} (g : Band t r p l s n) (d : On rule t r m)
    (eq : l=xs++ys) (ne : ys≠[]) :
    ∃ x e i j a, i+j≤n ∧ Band x e p xs s i ∧ On rule x e a ∧ Tier x e j := by
  induction g generalizing xs with
  | one u c =>
    cases xs with
    | nil => exact (ne eq.symm).elim
    | cons => cases eq
  | add u c v ih =>
    cases xs with
    | nil =>
      exact ⟨_,_,_,_,_,Nat.le_refl _,.one u (modelHead c),bandOn v d,bandPeak v d⟩
    | cons =>
      injection eq with h eq'
      obtain ⟨_,_,_,_,_,b,g,a,z⟩ := ih eq'
      subst_vars
      exact ⟨_,_,_,_,_,by omega,.add u c g,a,z⟩

theorem cutPending {xs ys : List Raw} (g : Pending B D l p s n)
    (eq : l=xs++ys) (ne : ys≠[]) :
    ∃ x e i j, i+j≤n ∧ Pending x e xs p s i ∧ Tier x e j := by
  induction g generalizing xs with
  | neutral u a b h =>
    obtain ⟨_,_,_,_,_,le,g,d,t⟩ := cutBand b h eq ne
    exact ⟨_,_,_,_,by omega,.neutral u a g d,t⟩
  | @applied q z e l i v ih =>
    obtain ⟨_,_,_,_,le,k,t⟩ := ih (xs:=z::xs) (congrArg (List.cons z) eq)
    exact ⟨_,_,_,_,le,.applied k,t⟩
  | prepaid u _ ih =>
    obtain ⟨_,_,_,_,le,k,t⟩ := ih eq
    exact ⟨_,_,_,_,by omega,.prepaid u k,t⟩

theorem emptyTail (small : ¬Extra N) (lt : i+j<N)
    (w : EvenWalk p e s i) (v : Pending B D l p s j) : l=[] := by
  cases l with
  | nil => rfl
  | cons =>
    obtain ⟨_,_,_,_,le,g,d⟩ := cutPending v (xs:=[]) rfl (by simp)
    exact (small ⟨_,_,_,_,_,_,_,_,_,by omega,w,g,d⟩).elim

theorem peakCost (u : Peak x p e s n) : 0<n := by
  induction u <;> omega

/-- The restriction needed when cancelling before a wall. We only
exclude contacts whose square activates no later than the fixed
triple. A contact may still exist without this comparison. -/
def Calm (t : Raw) (N : Nat) :=
  ∀ {y r l e s i j}, i+j<N → EvenWalk y e s i → Pending t r l y s j →
    l=[] ∧ SingleRightFilter.Guard y ∧ ¬After rule (R t) (Q y)

def Shield (N : Nat) :=
  ∀ {t e s i m}, i<N → Pass rule t t e s i → e.length=s.length → On rule t s m →
    ahead t t → Live rule (R t) → Calm t N

theorem quietShield (quiet : ¬Contact N) : Shield N := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lt w b
  exact (quiet ⟨_,_,_,_,_,_,_,_,lt,w,b⟩).elim

theorem quickStep (fast : After rule a p) (d : Step rule p q) : After rule a q := by
  intro _ _ act
  obtain ⟨_,_,b,w⟩ := fast act
  obtain ⟨_,rfl,h⟩ := take d w
  exact ⟨_,_,by omega,h⟩

theorem quickFold (fast : After rule a p) (d : Fold q p e s n) : After rule a q :=
  SingleTimeBase.trans fast (foldClock d)

theorem cancelPrefix (no : ¬Earn N) (free : ¬Encounter N) (quiet : Calm t N)
    (le : i+j≤N) (u : Peak y p (z::(l ++ w::e)) s i)
    (v : Pending t D l y s j) (wall : Wall t w)
    (fast : After rule (R t) (stack (p ⋄ z) l ⋄ w))
    (clear : ¬Wall t (stack (p ⋄ z) l ⋄ w)) :
    ∃ r, s=l ++ w::r ∧ Fold (stack y l ⋄ w) (stack (p ⋄ z) l ⋄ w) e r i := by
  induction i using Nat.strongRecOn generalizing p y z l e s j with
  | ind i ih =>
    generalize shape : l ++ w :: e = ls at u
    cases u with
    | step d g =>
      subst ls
      have st := Step.left (stack_step (.left d (r:=z)) l) (r:=w)
      obtain ⟨_,eq,f⟩ := ih _ (by omega) (by omega) g v (quickStep fast st) (fun h => clear (.step st h))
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
        obtain ⟨_,eq,g⟩ := ih _ (by omega) (by omega) b (.applied v) (quickStep fast st)
          (fun bad => clear (.step st bad))
        exact ⟨_,congrArg (List.cons a') eq,.step st g⟩
    | @pair _ d b _ _ mid _ f h g len c =>
      subst ls
      have next := Pending.prepaid c v
      obtain ⟨_,a⟩ := pendingOn next
      have up := (peaks no free).1 (by omega) g a (by rw [List.length_cons,len])
      have st := Step.left (stack_step (fire (a:=d) (b:=b) (t:=z)) l) (r:=w)
      obtain ⟨_,eq₀,upper⟩ := ih _ (by omega) (by omega) up next (quickStep fast st)
        (fun bad => clear (.step st bad))
      rw [eq₀] at c
      obtain ⟨_,eq,lower⟩ := ih h (by omega) (by omega) c v (quickFold (quickStep fast st) upper)
        (fun bad => clear (.step st (foldWall upper bad)))
      exact ⟨_,eq,.step st (.join upper lower)⟩
    | lift g f =>
      have := peakCost g
      obtain ⟨rfl,guard,late⟩ := quiet (by omega) f v
      subst ls
      obtain ⟨_,act⟩ := pendingOn v
      obtain ⟨_,_,_,sh⟩ := shift no (by omega) guard f act
      have price := sh.price
      have a := exitActive sh.exit act
      have peak := (peaks no free).1 (by omega) sh.pass a sh.gain
      have whole := (peaks no free).2 (by omega) g peak a
      have move := (press no free (by omega) whole a wall).resolve_left clear
      exact (late (quickFold fast move)).elim

end FrontierResearch.SingleLinked1215

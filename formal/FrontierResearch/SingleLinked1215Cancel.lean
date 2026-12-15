import FrontierResearch.SingleLinked1215Prepare

/-! Split a composition one operand deeper than the erasure test. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

/-- Apply both operands. When the second one is blocked it must still be
at the front on reaching y, unless the whole computation is blocked.
The later certificate is used to rule out an intervening neutral lift. -/
theorem cancel (no : ¬Earn N) (free : ¬Encounter N) (le : i+j≤N)
    (u : Peak y p (z::w::e) s i) (v : Peak x y s r j) (a : On rule x r m)
    (wall : Wall t w) (openTop : ¬Wall t (p ⋄ z ⋄ w)) :
    ∃ l, s=w::l ∧ Fold (y ⋄ w) (p ⋄ z ⋄ w) e l i := by
  induction i using Nat.strongRecOn generalizing p y z e s j with
  | ind i ih =>
    cases u with
    | step d f =>
      obtain ⟨_,eq,g⟩ := ih _ (by omega) (by omega) f v
        (fun bad => openTop (.step (.left (.left d)) bad))
      exact ⟨_,eq,.step (.left (.left d)) g⟩
    | k => exact ⟨_,rfl,.step (.left .k) .here⟩
    | u f h =>
      have act : On rule (y ⋄ w) _ _ := .left (summit v a)
      have b := (peaks no free).1 (by omega) f act (by rw [List.length_cons,h])
      have g := (press no free (by omega) b act (Wall.arg wall)).resolve_left
        (fun bad => openTop (.step fire bad))
      exact ⟨_,rfl,.step fire g⟩
    | @pair _ d b _ _ mid _ f h g len c =>
      have z' := (peaks no free).2 (by omega) c v a
      have b' := (peaks no free).1 (by omega) g (summit z' a)
        (by rw [List.length_cons,len])
      obtain ⟨_,rfl,upper⟩ := ih _ (by omega) (by omega) b' z'
        (fun bad => openTop (.step (.left fire) bad))
      obtain ⟨_,eq,lower⟩ := ih _ (by omega) (by omega) c v
        (fun bad => openTop (.step (.left fire) (foldWall upper bad)))
      exact ⟨_,eq,.step (.left fire) (.join upper lower)⟩
    | lift g f =>
      have pos : ∀ {p x e r i}, Peak x p e r i → 0<i := by
        intro _ _ _ _ _ h
        induction h <;> omega
      have := pos g
      exact (free ⟨_,_,_,_,_,_,_,_,by omega,f,v,a⟩).elim


open SingleArity renaming trans → chase

/-- Count a head path without choosing a particular encoding of its length. -/
theorem countPath (h : Path rule p q) (e : List Raw) : ∃ n, Fold q p e e n := by
  induction h with
  | done => exact ⟨_,.here⟩
  | more d _ ih =>
    obtain ⟨_,g⟩ := ih
    exact ⟨_,.step d g⟩

theorem onCost (a : On rule p e n) (b : On rule p e m) : n=m := by
  suffices h : ∀ {x : Raw} {i j}, On rule x [] i → On rule x [] j → i=j from
    h (SingleTwinSim.pack a) (SingleTwinSim.pack b)
  intro x i
  induction i using Nat.strongRecOn generalizing x with
  | ind i ih =>
    intro j u v
    rcases activeStep u with rfl | ⟨_,d⟩
    · cases u;cases v;rfl
    obtain ⟨_,rfl,f⟩ := take d u
    obtain ⟨_,rfl,g⟩ := take d v
    exact congrArg Nat.succ (ih _ (by omega) f g)

theorem foldCost (u : Fold v p e s i) (a : On rule v s m)
    (b : On rule p e (j+m)) : i=j :=
  Nat.add_right_cancel (onCost (foldOn u a) b)

/-- A preceding neutral walk and the list at which it continues.
The price includes the following fold but excludes the endpoint activation. -/
def Source (p : Raw) (s : List Raw) (n : Nat) :=
  ∃ y e l i j, i+j=n ∧ EvenWalk y e l i ∧ Fold p y l s j

theorem fromWalk (u : EvenWalk p e s n) : Source p s n :=
  ⟨_,_,_,_,_,Nat.add_zero _,u,.here⟩

theorem moveSource (h : Source p e n) (k : Fold q p e s i) : Source q s (n+i) := by
  obtain ⟨_,_,_,_,_,eq,f,g⟩ := h
  exact ⟨_,_,_,_,_,by omega,f,.join g k⟩

theorem sourceLive (h : Source p e i) (a : On rule p e m) : Live rule (R p) := by
  obtain ⟨_,_,_,_,_,_,f,g⟩ := h
  obtain ⟨_,_,_,_,v,b⟩ := downstream g f
  obtain ⟨_,_,k⟩ := shortAct (same _ _) a b
  exact walkLive v k

/-- This fold must contain a final lift. Its target y is still allowed
some head steps before the given endpoint x. -/
def LastZero (x p : Raw) (e s : List Raw) :=
  ∃ y l i j, Fold (R y) p e l i ∧ EvenWalk y l s j ∧ Path rule y x

theorem carry (k : Fold q p e l i) (h : LastZero x q l s) : LastZero x p e s := by
  obtain ⟨_,_,_,_,f,u,g⟩ := h
  exact ⟨_,_,_,_,.join k f,u,g⟩

theorem pursue (h : LastZero x p e s) (k : Path rule x v) : LastZero v p e s := by
  obtain ⟨_,_,_,_,f,u,g⟩ := h
  exact ⟨_,_,_,_,f,u,chase g k⟩

theorem priceLast (h : LastZero x p e s) (a : On rule x s m) (b : On rule p e (n+m)) :
    ∃ y l i j, i+j≤n ∧ Fold (R y) p e l i ∧ EvenWalk y l s j ∧ Path rule y x := by
  obtain ⟨_,_,_,_,f,u,g⟩ := h
  obtain ⟨_,k⟩ := countPath g s
  have := foldCost (.join (.lift f u) k) a b
  exact ⟨_,_,_,_,by omega,f,u,g⟩

end FrontierResearch.SingleLinked1215

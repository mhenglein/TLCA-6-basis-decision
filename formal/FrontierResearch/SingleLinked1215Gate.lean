import FrontierResearch.SingleLinked1215Trail

/-! Neutrality at a guarded term. A maximal *self* passage would
force a shorter maximal self passage. An equal-length walk can persist
by leaving the square with one extra operand. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleRightFilter (Guard avoid)

theorem locked (no : ¬Earn N) (b : n≤N) (g : Guard p)
    (u : Pass rule p x e r n) (act : On rule x r m)
    (maxi : e.length=r.length+1) :
    Direct n p x r := by
  induction n using Nat.strongRecOn generalizing p e with
  | ind n ih =>
    cases casesPass u with
    | @step _ q _ _ _ _ d v =>
      have h : Guard q := by
        cases g with
        | k => exact (stuckK d).elim
        | u => exact (nu d).elim
        | name => cases d
        | left | right => exact (stuckU d).elim
        | step f y => cases SingleSuffix.unique d f; exact y
      obtain ⟨clock,_,_,lt,w⟩ := ih _ (by omega) (by omega) h v maxi
      exact ⟨before (.left d) (weaken clock),_,_,by omega,w⟩
    | k | u => cases g with | step s => cases s
    | one => apply False.elim; simp only [List.length_cons] at maxi;omega
    | inner f v =>
      have h := upper no (by omega) f (.right v act)
      have l := h.1
      rw [List.length_cons] at l
      have a := (upper no (by omega) v act).1
      cases g with
      | step d => exact (stuckU d).elim
      | right z =>
        have loss := z f
        rw [List.length_cons] at loss
        exact False.elim (by omega)
      | left y =>
        obtain ⟨c,_,_,lt,w⟩ := ih _ (by omega) (by omega) y v (by omega)
        have t : After rule _ _ := (h.2 (by rw [List.length_cons];omega)).1
        exact ⟨before fire (both (SingleTimeBase.trans t (weaken c)) refl),_,_,by omega,w⟩
    | endBlock f w =>
      have h := upper no (by omega) f (along w act)
      have a := h.1
      have l := walkUpper no (by omega) w act
      exact ⟨before fire (h.2 (by omega)).1,_,_,by omega,_,_,w,by omega⟩

theorem earlyExcludes (c : Later rule (Q t) (R t)) (z : Live rule (Q t))
    (h : ahead t t) : False := by
  apply no_loop _ z
  intro _ _ a
  obtain ⟨_,_,lt,w⟩ := c a
  obtain ⟨_,_,le,y⟩ := h w
  exact ⟨_,_,Nat.lt_of_le_of_lt le lt,y⟩

/-- The data behind the zero total gain when the square is entered.
The loss can be an actual pass or a push on entering the left child. -/
inductive ExitSquare (y : Raw) (s : List Raw) : List Raw → Nat → Prop
  | push : ExitSquare y s (y::s) 0
  | loss {r : List Raw} {j : Nat} :
      Pass rule y y s r j → r.length = s.length+1 → ExitSquare y s r j

theorem exitActive (v : ExitSquare y s r j) (a : On rule y r m) :
    On rule (Q y) s (j+m) := by
  cases v with
  | push => rw [Nat.zero_add]; exact .left a
  | loss f _ => exact .right f a

theorem gateCases (no : ¬Earn N) (b : n≤N)
    (w : EvenWalk t e r n) (a : On rule t r m) :
    (∃ s i j, n=i+j ∧ Pass rule t (Q t) e s i ∧ e.length=s.length+1 ∧
        ExitSquare t s r j) ∨
    (∃ s i j, n=i+j ∧ Pass rule t (Q t) e s i ∧ e.length=s.length ∧
        Pass rule t t s r j ∧ s.length=r.length) ∨
    (∃ s i j, n=i+j ∧ Pass rule t (Q t) e s i ∧ s.length=e.length+1 ∧
        Pass rule t t s r j ∧ s.length=r.length+1) := by
  obtain ⟨_,_,v,eq⟩ := w
  cases v with
  | left h => cases h; apply False.elim;rw [List.length_cons] at eq;omega
  | @right _ _ _ _ _ _ _ s _ _ _ f g =>
    have i := (upper no (by omega) f (along g a)).1
    cases g with
    | left g =>
      cases g
      exact .inl ⟨_,_,_,rfl,f,eq,.push⟩
    | right u v =>
      cases v
      have j := (upper no (by omega) u a).1
      by_cases gain : e.length ≤ s.length
      · by_cases same : e.length=s.length
        · exact .inr (.inl ⟨_,_,_,rfl,f,same,u,by omega⟩)
        exact .inr (.inr ⟨_,_,_,rfl,f,by omega,u,by omega⟩)
      exact .inl ⟨_,_,_,rfl,f,by omega,.loss u (by omega)⟩


theorem noGuardMax (no : ¬Earn N) (b : j≤N) (g : Guard t)
    (u : Pass rule t t s r j) (a : On rule t r m) (hi : s.length=r.length+1) : False := by
  induction j using Nat.strongRecOn generalizing s with
  | ind j ih =>
    obtain ⟨later,_,_,lt,w⟩ := locked no b g u a hi
    have z : Live rule (Q t) := ⟨_,_,.right u a⟩
    rcases gateCases no (by omega) w a with
      ⟨_,_,_,rfl,f,l,exit⟩|⟨_,_,_,rfl,f,l,v,_⟩|⟨_,_,_,rfl,_,_,v,e⟩
    · have early := (upper no (by omega) f (exitActive exit a)).2 (by omega)
      exact earlyExcludes later z early.1
    · have early := (upper no (by omega) f (.right v a)).2 (by omega)
      exact earlyExcludes later z early.1
    exact ih _ (by omega) (by omega) v e

/-- The input to the next walk is existential. The list on which the
square activates is recorded without replacement. -/
structure Shift (t : Raw) (e r s : List Raw) (n i j : Nat) : Prop where
  price : n=i+j
  pass : Pass rule t (Q t) e s i
  gain : e.length=s.length+1
  exit : ExitSquare t s r j
  clock : ahead t t
  next : Direct i t (Q t) s

theorem shift (no : ¬Earn N) (b : n≤N) (g : Guard t)
    (w : EvenWalk t e r n) (a : On rule t r m) :
    ∃ s i j, Shift t e r s n i j := by
  rcases gateCases no b w a with
    ⟨_,_,_,rfl,f,l,exit⟩|⟨_,_,_,rfl,f,l,v,u⟩|⟨_,_,_,rfl,_,_,v,k⟩
  · have act := exitActive exit a
    have early := (upper no (by omega) f act).2 (by omega)
    exact ⟨_,_,_,rfl,f,l,exit,early.1,locked no (by omega) g f act l⟩
  · have h := (upper no (by omega) f (.right v a)).2 (by omega)
    have y := (upper no (by omega) v a).2 (by omega)
    obtain ⟨_,sp,k⟩ := y.2 h.1 ⟨_,_,.right f (.right v a)⟩
    exact (avoid sp (by omega) g).elim
  exact (noGuardMax no (by omega) g v a k).elim

/-- A finite chain. Every shift shortens the walk even when the
exit and the subsequent activation are counted. -/
inductive Sequence (t : Raw) : Raw → Nat → Prop
  | first : Sequence t t 0
  | next {p : Raw} {k : Nat} : Sequence t p k → Guard p →
      Later rule (R p) (R (Q p)) → ahead p p → Sequence t (Q p) (k+1)

/-- Constructive form. If every reachable term in this finite window
is guarded then the indicated neutral walk cannot occur. -/
theorem forced (no : ¬Earn N) (b : n≤N)
    (w : EvenWalk t e r n) (a : On rule t r m) (s₀ : Sequence z t k)
    (all : ∀ {v l e' r' i j}, Sequence z v (k+l) → l+i+j≤n+m → l+i≤n →
      EvenWalk v e' r' i → On rule v r' j → Guard v) : False := by
  induction n using Nat.strongRecOn generalizing t k e r m with
  | ind n ih =>
    have g := all (l:=0) s₀ (by omega) (by omega) w a
    obtain ⟨s,i,j,h⟩ := shift no b g w a
    obtain ⟨c,_,_,lt,p⟩ := h.next
    have eq := h.price
    apply ih _ (by omega) (by omega) p (exitActive h.exit a) (.next s₀ g c h.clock)
    intro v l e' r' i' j' u x y o d
    rw [show k+1+l=k+(l+1) by omega] at u
    exact all u (by omega) (by omega) o d

end FrontierResearch.SingleLinked1215

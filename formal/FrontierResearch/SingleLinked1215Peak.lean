import FrontierResearch.SingleLinked1215Gate

/-! Composition on the inner occurrence. Adapted from SingleTwinJoin.
The lift through the terminal triple leaves a new obstruction. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleRightFilter (Guard)

inductive Peak : Raw → Raw → List Raw → List Raw → Nat → Prop
  | step {x p q : Raw} {e r : List Raw} {n : Nat} : Step rule p q → Peak x q e r n → Peak x p e r (n+1)
  | k {x y : Raw} {e : List Raw} : Peak x (.k ⋄ x) (y::e) e 1
  | u {x y z : Raw} {e r : List Raw} {n : Nat} : Pass rule y (x ⋄ z) (R z::e) r n → r.length=e.length →
      Peak x (.u ⋄ x) (y::z::e) (z::r) (n+1)
  | pair {x a b y : Raw} {e s r : List Raw} {i j : Nat} : Pass rule b (a ⋄ y) (R y::e) s i →
      s.length=e.length → Peak x a (y::s) r j →
      Peak x (.u ⋄ a ⋄ b) (y::e) r (i+j+1)
  | lift {x p : Raw} {e s r : List Raw} {i j : Nat} : Peak (R x) p e s i → EvenWalk x s r j →
      Peak x p e r (i+j)

theorem peakGuard (u : Peak x p e r n) : Guard p := by
  induction u with
  | step s _ ih => exact .step s ih
  | k => exact .k
  | u => exact .u
  | pair _ _ _ ih => exact .left ih
  | lift _ _ ih => exact ih

theorem peakGain (u : Peak x p e r n) : e.length=r.length+1 := by
  induction u with
  | step _ _ ih => exact ih
  | k => rfl
  | u _ h => simp only [List.length_cons,h]
  | pair _ eq _ ih => rw [List.length_cons,eq] at ih;exact ih
  | lift _ h ih =>
    obtain ⟨_,_,_,eq⟩ := h
    rw [ih,eq]

/-- An activation transfers. A head contraction may itself create a
whole application, so there is no assertion of an original subterm x. -/
theorem summit (u : Peak x p e r n) (a : On rule x r m) : On rule p e (n+m) := by
  induction u generalizing m with
  | step s _ ih =>
    rw [Nat.add_right_comm];exact SingleFollow.push s (ih a)
  | k => exact .right .k a
  | u v _ => exact .right (.u (.left (.right v (.left .here)))) a
  | pair v _ _ ih =>
    rw [Nat.add_right_comm,Nat.add_assoc _ _ m,← Nat.add_right_comm _ 1]
    exact .left (.right (.u (.left (.right v (.left .here)))) (ih a))
  | lift _ h ih =>
    obtain ⟨_,_,v,_⟩ := h
    rw [Nat.add_assoc]
    exact ih (along v a)

def Encounter (N : Nat) :=
  ∃ (y x : Raw) (e s r : List Raw) (i j m : Nat),
    i+j<N ∧ EvenWalk y e s i ∧ Peak x y s r j ∧ On rule x r m

def Reaches (N : Nat) := ∀ {p x e r i m}, i<N →
    Pass rule p x e r i → On rule x r m → e.length=r.length+1 → Peak x (p ⋄ x) e r i

def Composes (N : Nat) := ∀ {x y p z e s r i j m}, i+j<N →
    Peak y p (z::e) s i → Peak x y s r j → On rule x r m → Peak x (p ⋄ z) e r (i+j)

theorem descentJoin (no : ¬Encounter N) (reach : Reaches N) (join : Composes N)
    (b : i+j≤N) (u : Peak y p (z::e) s i) (v : Peak x y s r j) (a : On rule x r m) :
    Peak x (p ⋄ z) e r (i+j) := by
  cases u with
  | step d g =>
    rw [Nat.add_right_comm]
    exact .step (.left d) (join (by omega) g v a)
  | k =>
    rw [Nat.add_comm]
    exact .step .k v
  | u g l =>
    rw [Nat.add_right_comm]
    exact .pair g l v
  | @pair _ d b' _ _ mid _ f h g l w =>
    have z' : Peak x (d ⋄ z) mid r (h+j) := join (by omega) w v a
    have p' := reach (by omega) g (summit z' a) (by rw [List.length_cons,l])
    rw [Nat.add_right_comm,Nat.add_assoc f]
    exact .step fire (join (by omega) p' z' a)
  | lift f w =>
    have nz : ∀ {x p e r i}, Peak x p e r i → 0<i := by
      intro _ _ _ _ _ h
      induction h <;> omega
    have := nz f
    exact (no ⟨_,_,_,_,_,_,_,_,by omega,w,v,a⟩).elim


theorem descentReach (no : ¬Earn N) (reach : Reaches N) (join : Composes N)
    (b : n≤N) (v : Pass rule p x e r n) (a : On rule x r m)
    (hi : e.length=r.length+1) : Peak x (p ⋄ x) e r n := by
  cases casesPass v with
  | step d g => exact .step (.left d) (reach (by omega) g a hi)
  | k => exact .k
  | u g =>
    rw [List.length_cons,List.length_cons,List.length_cons] at hi
    exact .u g (by omega)
  | one => apply False.elim; simp only [List.length_cons] at hi;omega
  | inner f g =>
    have l := (upper no (by omega) f (.right g a)).1
    have h := (upper no (by omega) g a).1
    rw [List.length_cons] at l
    have pb := reach (by omega) f (.right g a) (by rw [List.length_cons];omega)
    have pa := reach (by omega) g a (by omega)
    exact .step fire (join (by omega) pb pa a)
  | endBlock f w =>
    have l := (upper no (by omega) f (along w a)).1
    have g := walkUpper no (by omega) w a
    have pb := reach (by omega) f (along w a) (by omega)
    exact .step fire (.lift pb ⟨_,_,w,by omega⟩)

/-- The strict cutoffs skip the activation cost. -/
theorem peaks (no : ¬Earn N) (free : ¬Encounter N) :
    Reaches (N+1) ∧ Composes (N+1) := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    have small : Reaches n ∧ Composes n := by
      cases n with
      | zero => exact ⟨fun h => (Nat.not_lt_zero _ h).elim,fun h => (Nat.not_lt_zero _ h).elim⟩
      | succ q =>
        apply ih q (by omega) (fun u => no (grow u (by omega)))
        rintro ⟨_,_,_,_,_,_,_,_,lt,h⟩
        exact free ⟨_,_,_,_,_,_,_,_,Nat.lt_succ_of_lt lt,h⟩
    exact ⟨fun lt => descentReach no small.1 small.2 (Nat.le_of_lt_succ lt),
      fun lt => descentJoin free small.1 small.2 (Nat.le_of_lt_succ lt)⟩

theorem topPass (v : Tower y s x r n) (a : On rule x r m) :
    ∃ p z e i j, y=p ⋄ z ∧ i≤n ∧ Pass rule p z s e i ∧ s.length=e.length+1 ∧
      On rule z e j := by
  induction v generalizing m with
  | one eq _ u l => exact ⟨_,_,_,_,_,eq,Nat.le_refl _,u,l,a⟩
  | more _ _ u _ ih =>
    obtain ⟨_,_,_,_,_,eq,le,f,h,g⟩ := ih (.right u a)
    exact ⟨_,_,_,_,_,eq,by omega,f,h,g⟩

theorem elevated (no : ¬Earn N) (free : ¬ Encounter N) (b : n≤N)
    (v : Raised n x r) (a : On rule x r m) : False := by
  obtain ⟨_,_,_,_,_,lt,w,t⟩ := v
  obtain ⟨_,_,_,_,_,rfl,le,f,h,g⟩ := topPass t a
  exact free ⟨_,_,_,_,_,_,_,_,by omega,w,(peaks no free).1 (by omega) f g h,g⟩


/-- The obstruction forced before an earlier encounter could be used
in a composition proof. Each of the two sums is the entire route cost
up to the final active payload. -/
structure Junction (y x : Raw) (e s r l : List Raw) (i j m k n : Nat) : Prop where
  ordinary : ¬Earn (i+j)
  earlier : ¬Encounter (i+j)
  walk : EvenWalk y e s i
  peak : Peak x y s r j
  act : On rule x r m
  move : Shift y e s l i k n
  form : Peak (Q y) (R y) e l k

def NoJunction := ∀ {y x e s r l i j m k n}, ¬Junction y x e s r l i j m k n

theorem firstJunction (test : NoJunction) (no : ¬Earn N) : ¬ Encounter N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rintro ⟨y,x,e,s,r,i,j,m,lt,w,p,a⟩
    have small : ¬Earn (i+j) := fun v => no (grow v (by omega))
    have early := ih _ lt small
    obtain ⟨l,k,n,u⟩ := shift small (by omega) (peakGuard p) w (summit p a)
    have := u.price
    have h := (peaks small early).1 (by omega) u.pass (exitActive u.exit (summit p a)) u.gain
    exact test ⟨small,early,w,p,a,u,h⟩

/-- A first event which does not already force a junction must use
the square with zero gain. It receives the very same stack s. -/
structure Flat (t : Raw) (e s r : List Raw) (i j m k : Nat) : Prop
    extends First t e s r i j m k where
  earlier : ¬ Encounter (i+j)
  gainOne : e.length=s.length+1
  equal : s.length=r.length
  direct : Direct i t (Q t) s
  form : Peak (Q t) (R t) e s i

theorem level (no : ¬ Earn N) (free : ¬ Encounter N)
    (u : Pass rule p x e r n) (b : n≤N) (live : Live rule p)
    (maxi : e.length=r.length+1) (act : On rule x r m) :
    ¬ ¬ Direct n p x r :=
  fun h => dormant no b u act maxi h (fun v => elevated no free b v act) live

theorem classified (test : NoJunction) (h : First t e s r i j m k)
    (flat : ¬ Flat t e s r i j m k) : False := by
  have free := firstJunction test h.least
  have z := h.defect
  have l := h.innerLo
  have hi := h.outerHi
  have pos := h.gain
  have live : Live rule t := ⟨_,_,h.act⟩
  have a : On rule (Q t) s (j+m) := .right h.inner h.act
  by_cases eq : s.length=r.length
  · have maxi : e.length=s.length+1 := by omega
    apply level h.least free h.outer (by omega) live maxi a
    intro d
    have f := (peaks h.least free).1 (by omega) h.outer a maxi
    exact flat ⟨h,free,maxi,eq,d,f⟩
  exact level h.least free h.inner (by omega) live (by omega) h.act
    (faster h.clock ⟨_,_,a⟩)

/-- Both tests remain hypotheses. The implication is for closed beta
with no eta. -/
theorem splitClosed (test : NoJunction)
    (flat : ∀ {t e s r i j m k}, ¬ Flat t e s r i j m k) :
    ¬Complete (LastBlock.basis rule) :=
  closed (fun h _ => classified test h flat)

end FrontierResearch.SingleLinked1215

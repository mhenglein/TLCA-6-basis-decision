import FrontierResearch.SingleLinked1215Loop

/-! Maximal passages over an active input. The failure of a smaller
terminal configuration forces the operator to be dead. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

/-- A walk in the terminal triple ending at the given copy and stack.
Its two unused arguments are deliberately quantified. -/
def EvenWalk (x : Raw) (e s : List Raw) (m : Nat) :=
  ∃ a b, Walk rule a b x tri thd e s m ∧ e.length=s.length

/-- The endpoint is reached by one or more maximal passes. Each operator
in the chain has no internal activation on *any* stack. -/
inductive Tower (y : Raw) (s : List Raw) : Raw → List Raw → Nat → Prop
  | one {a x : Raw} {r : List Raw} {n : Nat} :
      y=a ⋄ x → ¬ Live rule a → Pass rule a x s r n → s.length=r.length+1 →
      Tower y s x r n
  | more {a x : Raw} {l r : List Raw} {i n : Nat} :
      Tower y s (a ⋄ x) l i → ¬ Live rule a → Pass rule a x l r n →
      l.length=r.length+1 → Tower y s x r (i+n)

theorem powered (v : Tower y s x r n) (h : On rule x r m) :
    On rule y s (n+m) ∧ r.length < s.length ∧ Below x y := by
  induction v generalizing m with
  | one h' _ g eq =>
    subst y
    exact ⟨.right g h,by omega,.right0⟩
  | more _ _ g eq ih =>
    obtain ⟨a,b,c⟩ := ih (.right g h)
    refine ⟨by rw [Nat.add_assoc];exact a,by omega,?_⟩
    clear a b ih
    have aux : ∀ {p x w}, Below (p ⋄ x) w → Below x w := by
      intro p x w v
      induction v with
      | left0 => exact .left .right0
      | right0 => exact .right .right0
      | left _ f => exact .left f
      | right _ f => exact .right f
    exact aux c

def Raised (n : Nat) (x : Raw) (r : List Raw) :=
  ∃ y e s i j, i+j<n ∧ EvenWalk y e s i ∧ Tower y s x r j

def Direct (n : Nat) (p x : Raw) (r : List Raw) :=
  Later rule (p ⋄ x) (R x) ∧ ∃ e i, i<n ∧ EvenWalk x e r i

theorem upper (no : ¬ Earn N) (d : n≤N) (v : Pass rule p x e r n) (a : On rule x r m) :
    Bound p x e r n :=
  (SingleRightEvent.trace v a).resolve_left (fun h => no (grow h d))

theorem walkUpper (no : ¬ Earn N) (d : n<N) (v : Walk rule a b x tri thd e r n)
    (h : On rule x r m) : e.length ≤ r.length := by
  have u : SingleRightEvent.IH N := by
    intro _ _ _ _ i _ k g t
    exact .inr (upper no (Nat.le_of_lt k) g t)
  exact (SingleRightEvent.inside u v h d).resolve_left no

theorem nested (d : n≤N) (v : Raised n x r) : Raised N x r := by
  obtain ⟨_,_,_,_,_,k,b,h⟩ := v
  exact ⟨_,_,_,_,_,Nat.lt_of_lt_of_le k d,b,h⟩

/-- Negative form avoids deciding liveness. First rule out liveness
of a in the inner case. Only then append that dead operator to the
chain used for b. -/
theorem dormant (no : ¬ Earn N) (bound : n≤N)
    (h : Pass rule p x e r n) (act : On rule x r m) (maxi : e.length=r.length+1)
    (base : ¬ Direct n p x r) (high : ¬ Raised n x r) : ¬Live rule p := by
  induction n using Nat.strongRecOn generalizing p x e r m with
  | ind n ih =>
    cases casesPass h with
    | step d v =>
      apply no_move d
      apply ih _ (by omega) (by omega) v act maxi
      · rintro ⟨delay,_,_,l,w⟩
        exact base ⟨before (.left d) (weaken delay),_,_,by omega,w⟩
      exact fun u => high (nested (by omega) u)
    | k => exact noK
    | u => exact noU
    | one => simp only [List.length_cons] at maxi;omega
    | inner f u =>
      have bf := upper no (by omega) f (.right u act)
      have lf := bf.1
      have lu := (upper no (by omega) u act).1
      rw [List.length_cons] at lf
      have cl : After rule _ _ := (bf.2 (by rw [List.length_cons];omega)).1
      have dead := ih _ (by omega) (by omega) u act (by omega)
        (fun ⟨delay,_,_,l,w⟩ =>
          base ⟨before fire (both (SingleTimeBase.trans cl (weaken delay)) refl),
            _,_,by omega,w⟩)
        (fun v => high (nested (by omega) v))
      apply no_ap (no_ap noU dead)
      apply ih _ (by omega) (by omega) f (.right u act) (by simp only [List.length_cons];omega)
      · rintro ⟨_,_,_,l,w⟩
        exact high ⟨_,_,_,_,_,by omega,w,.one rfl dead u (by omega)⟩
      rintro ⟨_,_,_,_,_,l,w,c⟩
      exact high ⟨_,_,_,_,_,by omega,w,.more c dead u (by omega)⟩
    | endBlock f w =>
      have bf := upper no (by omega) f (along w act)
      have l := bf.1
      have d := walkUpper no (by omega) w act
      exact False.elim (base ⟨before fire (bf.2 (by omega)).1,
        _,_,by omega,_,_,w,by omega⟩)


theorem usable (l : Live rule y) (v : Pass rule y x e r i)
    (h : r.length ≤ e.length) : ∃ a b, Path rule y (.u ⋄ a ⋄ b) := by
  induction i using Nat.strongRecOn generalizing y with
  | ind i ih =>
    cases casesPass v with
    | step d w =>
      obtain ⟨_,_,g⟩ := l
      obtain ⟨_,_,k⟩ := take d g
      obtain ⟨_,_,x⟩ := ih _ (by omega) ⟨_,_,k⟩ w
      exact ⟨_,_,.more d x⟩
    | k => exact (noK l).elim
    | u => exact (noU l).elim
    | one => apply False.elim; simp only [List.length_cons] at h;omega
    | inner | endBlock => exact ⟨_,_,.done⟩

/-- Neutrality forces a two-argument U head and precludes a loop
certificate for this square. -/
theorem neutralHead (v : EvenWalk y e r n) (act : On rule y r m) :
    (∃ a b, Path rule y (.u ⋄ a ⋄ b)) ∧ ¬Sealed y := by
  have l : Live rule y := ⟨_,_,act⟩
  obtain ⟨_,_,u,eq⟩ := v
  refine ⟨?_,fun h => dark h (.feed .root) ⟨_,_,along u act⟩⟩
  cases u with
  | left g => cases g;apply False.elim;simp only [List.length_cons] at eq;omega
  | right f g =>
    cases g with
    | left v =>
      cases v
      exact usable l f (by simp only [List.length_cons] at eq;omega)
    | right h v =>
      cases v
      have choose : ∀ {w i j}, Pass rule y (Q y) e w i → Pass rule y y w r j →
          ∃ a b, Path rule y (.u ⋄ a ⋄ b) := by
        intro w i j f h
        by_cases k : r.length ≤ w.length
        · exact usable l h k
        exact usable l f (by omega)
      exact choose f h

theorem faster (a : ahead t t) (v : Live rule (Q t)) : ¬Direct n t t r := by
  rintro ⟨c,_⟩
  apply no_loop _ v
  intro e i u
  obtain ⟨_,_,lt,w⟩ := c u
  obtain ⟨_,_,le,h⟩ := a w
  exact ⟨_,_,Nat.lt_of_le_of_lt le lt,h⟩

/-- Test the smaller computations on the same stacks. Every premise
keeps the actual event and the no-smaller-event hypothesis. -/
theorem narrower (no : ¬Earn (i+j))
    (u : Pass rule t (Q t) e s i) (v : Pass rule t t s r j) (a : On rule t r m)
    (p : r.length < e.length) (b : r.length ≤ s.length) (early : ahead t t)
    (second : s.length=r.length+1 → ¬Raised j t r)
    (first : s.length=r.length → ¬Raised i (Q t) s)
    (direct : s.length=r.length → ¬Direct i t (Q t) s) : False := by
  have l : Live rule t := ⟨_,_,a⟩
  have act := Active.right v a
  have lu := (upper no (Nat.le_add_right _ _) u act).1
  have lv := (upper no (Nat.le_add_left _ _) v a).1
  by_cases same : s.length=r.length
  · exact dormant no (by omega) u act (by omega) (direct same) (first same) l
  exact dormant no (by omega) v a (by omega) (faster early ⟨_,_,act⟩) (second (by omega)) l


structure First (t : Raw) (e s r : List Raw) (i j m k : Nat) : Prop where
  least : ¬Earn (i+j)
  outer : Pass rule t (Q t) e s i
  inner : Pass rule t t s r j
  act : On rule t r m
  gain : r.length < e.length
  outerLo : s.length ≤ e.length
  innerLo : r.length ≤ s.length
  outerHi : e.length ≤ s.length+1
  defect : k+s.length=r.length+1
  clock : ahead t t
  spine : Spine t t s r j k
  free : ¬SingleRightFilter.Guard t
  openHead : ¬Sealed t
  positions : ¬Both t
  stored : ∀ {x}, Shrink rule t x →
    (∀ q, Path rule (Q x) q → Below x q) ∧ (∀ w, Path rule (R x) w → Below x w)

def Residue (t : Raw) (s r : List Raw) (i j : Nat) :=
  (s.length=r.length+1 ∧ Raised j t r) ∨
  (s.length=r.length ∧ (Raised i (Q t) s ∨ Direct i t (Q t) s))

theorem smaller (h : First t e s r i j m k) (test : ¬ Residue t s r i j) : False :=
  narrower h.least h.outer h.inner h.act h.gain h.innerLo h.clock
    (fun eq p => test (.inl ⟨eq,p⟩))
    (fun eq p => test (.inr ⟨eq,.inl p⟩))
    (fun eq p => test (.inr ⟨eq,.inr p⟩))

theorem noEvent
    (test : ∀ {t e s r i j m k}, First t e s r i j m k → ¬ Residue t s r i j)
    (N : Nat) : ¬Earn N := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨t,e,s,r,i,j,m,k,cost,p,g,a,pos,o,b,l,d,cl,sp⟩
    have u := ih _ cost
    have h : First t e s r i j m k :=
      ⟨u,p,g,a,pos,o,b,l,d,cl,sp,SingleRightFilter.avoid sp (by omega),
        fun z => blocked z p g a,fun z => u (descend p g a pos z),
        fun v => prepared p g pos b v⟩
    exact smaller h (test h)

/-- A sufficient exclusion test for the last four-copy body. The
open premise is explicit. No eta or bounded computation is used. -/
theorem closed
    (test : ∀ {t e s r i j m k}, First t e s r i j m k → ¬ Residue t s r i j) :
    ¬ Complete (LastBlock.basis rule) :=
  SingleRightFilter.fourth (noEvent test)

end FrontierResearch.SingleLinked1215

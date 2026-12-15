import FrontierResearch.SingleLinked1215Wide

/-! Compare the square calculation with another argument, charging each separately. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)

/-- Every first slot encountered in an activated nonlosing
self calculation satisfies these conditions. -/
structure Ready (p t : Raw) (N : Nat) : Prop where
  early : ahead p t
  live : Live rule (R t)
  clear : Clear t p
  passage : ∃ e s i m, i≤N ∧ Pass rule p t e s i ∧ s.length≤e.length ∧ On rule t s m

theorem readyStep (h : Ready p t N) (d : Step rule p q) : Ready q t N := by
  obtain ⟨_,_,_,_,le,u,len,a⟩ := h.passage
  obtain ⟨_,rfl,v⟩ := needed d u
  exact ⟨hasty h.early d,h.live,clearNext h.clear d,_,_,_,_,by omega,v,len,a⟩

theorem readyInner (no : ¬Earn N) (h : Ready (.u ⋄ a ⋄ b) t N) : Ready a t N := by
  obtain ⟨_,_,_,_,le,u,len,act⟩ := h.passage
  cases casesPass u with
  | step d => exact (stuckU d).elim
  | inner f g =>
    have h' := upper no (by omega) f (.right g act)
    have z := h'.1
    rw [List.length_cons] at z
    have a := (upper no (by omega) g act).1
    have c := noInnerWall no (by omega) h.clear f (.right g act) (by omega)
    exact ⟨weaken (below h.early (h'.2 (by rw [List.length_cons];omega)).1),
      h.live,fun d bad => c (.pre d bad),_,_,_,_,by omega,g,by omega,act⟩
  | endBlock f w =>
    have low := walkUpper no (by omega) w act
    have z := (upper no (by omega) f (along w act)).2 (by omega)
    exact (noLate h.early h.live (before fire z.1)).elim

/-- Use the first input t only for its clear head path.
The model and actual lists are on the other input v. -/
theorem twoInputCanon (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i+j<N) (h : Ready p t N)
    (f : Pass rule p v e s i) (hi : e.length=s.length+1)
    (g : Peak x v s r j) (a : On rule x r m) : Canon p v e s i := by
  induction i using Nat.strongRecOn generalizing p e with
  | ind i ih =>
    have act := summit g a
    cases casesPass f with
    | step d u => exact canonStep d (ih _ (by omega) (by omega) (readyStep h d) u hi)
    | k => exact ⟨_,_,.inl rfl,fun _ => .done,Nat.le_refl _,f⟩
    | u => exact ⟨_,_,.inr rfl,fun _ => .done,Nat.le_refl _,f⟩
    | one => apply False.elim; simp only [List.length_cons] at hi;omega
    | @inner c b _ _ _ _ _ _ y u =>
      have lim := (upper no (by omega) y (.right u act)).1
      rw [List.length_cons] at lim
      have low := (upper no (by omega) u act).1
      have peak := (peaks no free).1 (by omega) u act (by omega)
      have first := ih _ (by omega) (by omega) (readyInner no h) u (by omega)
      have safe := notPlainR (canonUnary first) ⟨_,_,act⟩
      obtain ⟨_,_,op,d,_,prim⟩ := uniform no free (by omega) y
        (by rw [List.length_cons];omega) peak act safe
      rcases op with rfl|rfl
      · cases passesK prim
        exact canonPair first d _
      have blocked : Wall t (.u ⋄ (c ⋄ t) ⋄ R t) := .u (.core (.feed .root))
      exact (h.clear fire (.base (pathWall (SingleSuffix.left (d _) _) blocked))).elim
    | endBlock u w =>
      have high := (upper no (by omega) u (along w act)).1
      have low := walkUpper no (by omega) w act
      exact (free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,w,by omega⟩,g,a⟩).elim


/-- Both branches of the inner contraction propagate a guard.
The first test need not be neutral and its cost is separate. -/
theorem neutralGuard (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (lt : i+j<N) (h : Ready p t N) (slot : Slotted v)
    (f : Pass rule p v e s i) (len : e.length=s.length)
    (g : Peak x v s r j) (a : On rule x r m) : Guard (p ⋄ v) := by
  induction i using Nat.strongRecOn generalizing p e with
  | ind i ih =>
    have act := summit g a
    cases casesPass f with
    | step d u => exact .step (.left d) (ih _ (by omega) (by omega) (readyStep h d) u len)
    | k | one => apply False.elim; simp only [List.length_cons] at len;omega
    | u => exact .u
    | @inner c b _ _ mid _ _ _ y u =>
      have lim := (upper no (by omega) y (.right u act)).1
      rw [List.length_cons] at lim
      have low := (upper no (by omega) u act).1
      have first := readyInner no h
      by_cases hi : mid.length=s.length+1
      · have peak := (peaks no free).1 (by omega) u act hi
        have canon := twoInputCanon no free (by omega) first u hi g a
        have band := Band.one peak (canonUnary canon)
        have tail : Tier v s j := ⟨_,_,_,_,Nat.le_refl _,g,a⟩
        exact .step fire (wideNeutral no free quiet slot (l:=[]) (by omega)
          y (by rw [List.nil_append,List.length_cons];omega) band tail)
      have guard := ih _ (by omega) (by omega) first u (by omega)
      exact .step fire (maxGuard no free (by omega) y (by omega) (.right u act) guard)
    | @endBlock _ _ _ _ mid _ _ _ u w =>
      have high := (upper no (by omega) u (along w act)).1
      have low := walkUpper no (by omega) w act
      have ne : mid.length ≠ s.length := fun eq =>
        free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,w,eq⟩,g,a⟩
      have top := (peaks no free).1 (by omega) u (along w act) (by omega)
      exact .step fire (peakGuard top)

theorem noDeep (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield (N-1))
    (self : ∃ e s i m, i<N ∧ Pass rule x x e s i ∧ e.length=s.length ∧
      On rule x s m ∧ ahead x x ∧ Live rule (R x))
    (slot : Slotted v) (u : Deep x v s r k N) : False := by
  obtain ⟨_,_,_,_,lt,f,len,a,c,live⟩ := self
  obtain ⟨_,_,_,_,_,_,_,_,_,cost,d,len',b,act⟩ := u.data
  have ready : Ready x x (N-1) :=
    ⟨c,live,fun st => mayEscape ⟨_,_,.right f a⟩ st,_,_,_,_,by omega,f,by omega,a⟩
  have := stepsCost d.first
  have guard := neutralGuard (fun y => no (grow y (by omega)))
    (restrictFree free (by omega)) quiet (by omega) ready slot b len' u.peak act
  obtain ⟨clock,z⟩ := pivotClock no (by omega) d
  obtain ⟨_,sp,eq⟩ := ((upper no (by omega) d.second d.act).2
    (Nat.le_of_eq d.right.symm)).2 clock z
  have := d.right
  exact SingleRightFilter.avoid sp (by omega) guard


/-- The only remaining receiver. In particular, the square here
is that of v t. No change of the receiver or of x is permitted. -/
structure Sole (x t : Raw) (N : Nat) : Prop where
  seen : ∃ e s i m, i<N ∧ Pass rule x x e s i ∧ e.length=s.length ∧
    On rule x s m ∧ ahead x x ∧ Live rule (R x)
  route : ∃ e l i j k y v r, i+j<N ∧ Shift t e (t::l) l i k 0 ∧
    Corner t y v x l j r ∧ Guard t ∧ Path rule y (.u ⋄ x) ∧
    After rule (R x) (Q t) ∧ ∃ s b, OuterLoss x (v ⋄ t) s r b N ∧
      DeadEnd x (Q (v ⋄ t)) N

def SoleTest :=
  ∀ {x t N}, ¬Earn N → ¬Encounter N → Shield (N-1) → ¬Sole x t N

theorem onlyDead (test : SoleTest) : RemainingTest := by
  intro x t N no free quiet u
  obtain ⟨_,_,_,_,_,_,_,_,lt,f,c,g,d,fast,_,_,k⟩ := u.conditions
  have slot : Slotted _ := ⟨_,_,_,SingleSuffix.left c.first t,.inr d⟩
  exact test no free quiet (x:=x) (t:=t)
    ⟨u.seen,_,_,_,_,_,_,_,_,lt,f,c,g,d,fast,_,_,k (noDeep no free quiet u.seen slot)⟩

/-- No prior gain, clock or spine restriction is required here.
The two passes do need their common middle list and activation. -/
theorem allLinked (never : ∀ n, ¬Earn n) (f : Pass rule t (Q t) e s i)
    (g : Pass rule t t s r j) (a : On rule t r m) : e.length≤r.length := by
  have u := upper (never i) (Nat.le_refl _) f (.right g a)
  have v := upper (never j) (Nat.le_refl _) g a
  have h := u.1
  have z := v.1
  apply Nat.le_of_not_gt
  intro good
  have clock : ahead t t := (u.2 (by omega)).1
  obtain ⟨_,sp,eq⟩ := (v.2 (by omega)).2 clock ⟨_,_,.right f (.right g a)⟩
  exact never (i+j+1) ⟨_,_,_,_,_,_,_,_,by omega,f,g,a,good,by omega,by omega,h,eq,clock,sp⟩

theorem bySole (test : SoleTest) : ∀ n, ¬Earn n := byRemaining (onlyDead test)

theorem fullBySole (test : SoleTest) (n : Nat) : ¬Full n := by
  rintro ⟨_,_,_,_,_,_,_,_,f,g,a,h⟩
  exact Nat.not_lt_of_ge (allLinked (bySole test) f g a) h

theorem closedBySole (test : SoleTest) : ¬Complete (LastBlock.basis rule) :=
  SingleRightFilter.fourth (bySole test)

end FrontierResearch.SingleLinked1215

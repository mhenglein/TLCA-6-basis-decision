import FrontierResearch.SingleLinked1215Probe

/-! Sum all costs along the actual route. Compare the children of a
proper reduct of the square with the earliest activation of that square. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

inductive Trail (t : Raw) (r : List Raw) : Raw → List Raw → Nat → Prop
  | hit : Trail t r t r 0
  | left {p x : Raw} {e : List Raw} {n : Nat} :
      Trail t r p (x::e) n → Trail t r (p ⋄ x) e n
  | right {p x : Raw} {e s : List Raw} {i j : Nat} :
      Pass rule p x e s i → Trail t r x s j → Trail t r (p ⋄ x) e (i+j)

theorem finish (h : Trail t r p e n) (a : On rule t r m) : On rule p e (n+m) := by
  induction h with
  | hit => rw [Nat.zero_add];exact a
  | left _ ih => exact .left ih
  | right g _ ih => rw [Nat.add_assoc];exact .right g ih

theorem forget (h : Trail t r p e n) (b : n≤N) : Entry rule N t r p e := by
  induction h with
  | hit => exact .hit
  | left _ ih => exact .left (ih b)
  | right g _ ih => exact .right (by omega) g (ih (by omega))

theorem linkTrail {d : TriadRows.Row} {v : V 3} (h : Walk rule a b z d v e s i)
    (g : Trail t r (assign a b z v) s j) : Trail t r (run a b z d) e (i+j) := by
  induction d generalizing e i with
  | leaf => cases h;rw [Nat.zero_add];exact g
  | fork _ _ f k =>
    cases h with
    | left u => exact .left (f u)
    | right u h => rw [Nat.add_assoc];exact .right u (k h)

theorem cut (h : Trail t r (p ⋄ x) e n) :
    (p ⋄ x=t ∧ e=r ∧ n=0) ∨ Trail t r p (x::e) n ∨
    ∃ s i j, n=i+j ∧ Pass rule p x e s i ∧ Trail t r x s j := by
  cases h with
  | hit => exact .inl ⟨rfl,rfl,rfl⟩
  | left g => exact .inr (.inl g)
  | right v u => exact .inr (.inr ⟨_,_,_,rfl,v,u⟩)

theorem peel (h : Trail t r (p ⋄ x) e n) (lt : r.length < e.length) :
    Trail t r p (x::e) n ∨ ∃ s i j, n=i+j ∧ Pass rule p x e s i ∧ Trail t r x s j :=
  (cut h).resolve_left fun ⟨_,eq,_⟩ => by rw [eq] at lt;exact Nat.lt_irrefl _ lt

theorem tick (d : Step rule p q) (h : Trail t r p e n) (le : r.length≤e.length) :
    (p=t ∧ e=r ∧ n=0) ∨ ∃ i, n=i+1 ∧ Trail t r q e i := by
  induction d generalizing e n with
  | k =>
    rcases cut h with hit|v|⟨_,_,_,_,p,_⟩
    · exact .inl hit
    · rcases peel v (add le _) with w|⟨_,_,_,rfl,p,y⟩
      · cases w with
        | hit => exact (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_succ _) le)).elim
      cases p with
      | step s => cases s
      | k => exact .inr ⟨_,Nat.add_comm _ _,y⟩
    cases p with | step s => exact (stuckK s).elim
  | u =>
    rcases cut h with hit|v|⟨_,_,_,rfl,p,s⟩
    · exact .inl hit
    · rcases peel v (add le _) with w|⟨_,_,_,rfl,p,s⟩
      · rcases peel w (more (add le _) _) with h|⟨_,_,_,rfl,p,s⟩
        · cases h with
          | hit => exact (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_succ _)
              (Nat.le_trans (Nat.le_succ _) le))).elim
        cases p with
        | step y => cases y
        | u u => exact .inr ⟨_,Nat.add_right_comm _ _ _,linkTrail u s⟩
      cases p with
      | step y => exact (nu y).elim
      | one u => exact .inr ⟨_,Nat.add_right_comm _ _ _,linkTrail u s⟩
    cases p with
    | step y => exact (stuckU y).elim
    | two u => exact .inr ⟨_,Nat.add_right_comm _ _ _,linkTrail u s⟩
  | @left _ _ a y ih =>
    rcases cut h with hit|v|⟨_,_,_,rfl,p,s⟩
    · exact .inl hit
    · have i := add le a
      rcases ih v (Nat.le_of_lt i) with ⟨_,eq,_⟩|⟨_,rfl,g⟩
      · rw [eq] at i;exact False.elim (Nat.lt_irrefl _ i)
      exact .inr ⟨_,rfl,.left g⟩
    obtain ⟨_,rfl,w⟩ := needed y p
    exact .inr ⟨_,Nat.add_right_comm _ _ _,.right w s⟩


theorem ticks (d : Path rule p q) (h : Trail t r p e n) (le : r.length≤e.length) :
    Path rule p t ∨ ∃ i, i≤n ∧ Trail t r q e i := by
  induction d generalizing n with
  | done => exact .inr ⟨_,Nat.le_refl _,h⟩
  | more s _ ih =>
    rcases tick s h le with ⟨rfl,_,_⟩|⟨_,rfl,g⟩
    · exact .inl .done
    rcases ih g with v|⟨_,b,u⟩
    · exact .inl (.more s v)
    exact .inr ⟨_,Nat.le_succ_of_le b,u⟩

theorem noCut (h : Trail t r (p ⋄ x) e n) (ne : p ⋄ x ≠ t) :
    Trail t r p (x::e) n ∨ ∃ s i j, n=i+j ∧ Pass rule p x e s i ∧ Trail t r x s j :=
  (cut h).resolve_left fun ⟨eq,_,_⟩ => ne eq

/-- A route through the triple, stopping no sooner than one of the
three copies. The left case costs zero before entering the copy. -/
theorem throughTriple (h : Trail t r (R x) e n) (qne : Q x ≠ t) (rne : R x ≠ t) :
    ∃ s i j, n=i+j ∧ Walk rule .k .u x tri thd e s i ∧ Trail t r x s j := by
  rcases noCut h rne with v|⟨_,_,_,rfl,g,a⟩
  · exact ⟨_,_,_,(Nat.zero_add _).symm,.left .here,v⟩
  rcases noCut a qne with f|⟨_,_,_,rfl,v,f⟩
  · exact ⟨_,_,_,rfl,.right g (.left .here),f⟩
  exact ⟨_,_,_,(Nat.add_assoc _ _ _).symm,.right g (.right v .here),f⟩

/-- An upper bound on the gain of a route strictly cheaper than N. -/
def Fee (t : Raw) (N : Nat) (p : Raw) (d : Int) :=
  ∀ {r e n m}, n<N → Trail t r p e n → On rule t r m →
    (e.length : Int) ≤ r.length + d

variable {d f : Int}

theorem underlying (test : Cap t p d) (no : ¬ Earn N) : Fee t N p d :=
  fun k h v => (score test (forget h (Nat.le_of_lt k)) v).resolve_left no

theorem tripleFee (no : ¬Earn N) (test : Fee t N p d) (qne : Q p ≠ t) (rne : R p ≠ t) :
    Fee t N (R p) d := by
  intro r e n m b h a
  obtain ⟨_,_,_,rfl,w,g⟩ := throughTriple h qne rne
  have l := walkUpper no (by omega) w (finish g a)
  have := test (by omega) g a
  omega

theorem bigger (h : sizeOf t ≤ sizeOf p) :
    t ≠ Q p ∧ t ≠ R p ∧ sizeOf t ≤ sizeOf (R p) := by
  have x := larger (t:=p) (p:=Q p) .left0
  have y := larger (t:=p) (p:=R p) .left0
  exact ⟨fun e => by rw [e] at h;omega,fun e => by rw [e] at h;omega,by omega⟩

theorem zeroFee (no : ¬ Earn N) : Fee t N (R t) 0 :=
  tripleFee no (underlying (plain _ (Int.le_refl _)) no)
    (Ne.symm (bigger (Nat.le_refl _)).1) (Ne.symm (bigger (Nat.le_refl _)).2.1)

def Early (q p : Raw) := ¬ After rule p q

theorem earlyStep (v : Live rule p) (s : Step rule p w) (u : Path rule w q) :
    Early p q := by
  have h : After rule w q := by
    clear s
    induction u with
    | done => exact refl
    | more d _ ih => exact weaken (before d ih)
  exact fun a => no_loop (before s (SingleTimeBase.trans h a)) v

theorem earlyChild (no : ¬ Earn N) (fast : Early q (p ⋄ x)) (b : i≤N)
    (u : Pass rule p x e s i) (a : On rule x s m) (gain : s.length≤e.length) :
    Early q x :=
  fun late => fast (SingleTimeBase.trans ((upper no b u a).2 gain).1 late)

/-- With a slow last argument, either the route stays in the earlier
operator or it loses at least one in reaching the argument. -/
theorem slowTail (no : ¬Earn N) (b : n<N) (fast : Early q (p ⋄ x)) (slow : After rule x q)
    (test : Fee t N x d) (h : Trail t r (p ⋄ x) e n) (a : On rule t r m)
    (ne : p ⋄ x ≠ t) :
    (Early q p ∧ Trail t r p (x::e) n) ∨ (e.length : Int)+1 ≤ r.length + d := by
  rcases noCut h ne with v|⟨s,_,_,rfl,u,g⟩
  · exact .inl ⟨fun l => fast (both l slow),v⟩
  have l := test (by omega) g a
  have f : ¬ s.length ≤ e.length := fun h => earlyChild no fast (by omega) u (finish g a) h slow
  exact .inr (by omega)


/-- The first item is nearest the head. The last must have bound ≤ start.
Every item already stripped exposes one more operand on the stack. -/
inductive Tails (q t : Raw) (N : Nat) (start : Int) : List Raw → Prop
  | nil : Tails q t N start []
  | cons {x : Raw} {l : List Raw} :
      After rule x q → sizeOf t ≤ sizeOf x → Fee t N x (start + l.length) →
      Tails q t N start l → Tails q t N start (x::l)

theorem strip (no : ¬ Earn N) (b : n<N) (fast : Early q (stack p l))
    (tail : Tails q t N d l) (h : Trail t r (stack p l) e n) (a : On rule t r m)
    (le : (r.length : Int) + d ≤ e.length) :
    Early q p ∧ Trail t r p (l++e) n := by
  induction tail generalizing p with
  | nil => exact ⟨fast,h⟩
  | @cons x l late size fee _ ih =>
    obtain ⟨f,u⟩ := ih (p:=p ⋄ x) fast h
    have ne : p ⋄ x ≠ t := by
      intro eq
      have lt := larger (p:=p ⋄ x) (t:=x) .right0
      rw [eq] at lt
      omega
    rcases slowTail no b f late fee u a ne with y|v
    · exact y
    rw [List.length_append] at v
    exact False.elim (by omega)

theorem afterSquare (h : First t e s r i j m k)
    (st : Step rule (Q t) w) (path : Path rule w p) :
    Early (Q t) p ∧ ∃ n, n<j ∧ Trail t r p s n := by
  have q : On rule (Q t) s (j+m) := .right h.inner h.act
  refine ⟨earlyStep ⟨_,_,q⟩ st path,?_⟩
  have head : Trail t r (Q t) s j := .right h.inner .hit
  rcases tick st head h.innerLo with ⟨eq,_⟩|⟨_,rfl,g⟩
  · exact ((bigger (p:=t) (Nat.le_refl _)).1 eq.symm).elim
  rcases ticks path g h.innerLo with ret|⟨_,le,u⟩
  · have y := (h.stored (same _ _)).1 _ (.more st ret)
    exact (Nat.lt_irrefl _ (larger y)).elim
  exact ⟨_,Nat.lt_succ_of_le le,u⟩

theorem threshold (h : First t e s r i j m k)
    (st : Step rule (Q t) w) (path : Path rule w (stack p l))
    (tail : Tails (Q t) t (i+j) d l) (le : (r.length : Int) + d ≤ s.length) :
    Early (Q t) p ∧ ∃ n, n<j ∧ Trail t r p (l++s) n := by
  obtain ⟨fast,n,b,u⟩ := afterSquare h st path
  obtain ⟨f,g⟩ := strip h.least (by omega) fast tail u h.act le
  exact ⟨f,_,b,g⟩

theorem tally (h : First t e s r i j m k)
    (st : Step rule (Q t) w) (path : Path rule w (stack p l))
    (tail : Tails (Q t) t (i+j) d l) (le : (r.length : Int) + d ≤ s.length)
    (test : Fee t (i+j) p f) :
    (l.length : Int) + s.length ≤ r.length + f := by
  obtain ⟨_,_,b,g⟩ := threshold h st path tail le
  have := test (by omega) g h.act
  rw [List.length_append] at this
  omega

theorem feeUp (h : Fee t N p d) (le : d≤f) : Fee t N p f := by
  intro _ _ _ _ b g a
  have := h b g a
  omega

theorem tailR (h : First t e s r i j m k) (le : 0 ≤ d)
    (tail : Tails (Q t) t (i+j) d l) : Tails (Q t) t (i+j) d (R t :: l) :=
  .cons h.clock (bigger (Nat.le_refl _)).2.2 (feeUp (zeroFee h.least) (by omega)) tail

theorem tailRR (h : First t e s r i j m k) (le : 0 ≤ d)
    (tail : Tails (Q t) t (i+j) d l) : Tails (Q t) t (i+j) d (R (R t) :: l) := by
  obtain ⟨v,u,s⟩ := bigger (bigger (p:=t) (Nat.le_refl _)).2.2
  exact .cons (both h.clock (both h.clock h.clock)) s
    (feeUp (tripleFee h.least (zeroFee h.least) (Ne.symm v) (Ne.symm u)) (by omega)) tail


theorem selfOnly (h : Trail t r t e n) : e=r ∧ n=0 := by
  have aux : ∀ {p e n}, Trail t r p e n → (p=t ∧ e=r ∧ n=0) ∨ Below t p := by
    intro p e n g
    induction g with
    | hit => exact .inl ⟨rfl,rfl,rfl⟩
    | left _ ih =>
      rcases ih with ⟨rfl,_⟩|u
      · exact .inr .left0
      exact .inr (.left u)
    | right _ _ ih =>
      rcases ih with ⟨rfl,_⟩|u
      · exact .inr .right0
      exact .inr (.right u)
  exact ((aux h).resolve_right fun g => Nat.lt_irrefl _ (larger g)).2

theorem viaK (l : Live rule t) (h : Trail t r (.k ⋄ t) e n) : ∃ a, e=a::r ∧ n=1 := by
  have ne : Raw.k ⋄ t ≠ t := by
    intro he
    have := larger (p:=.k ⋄ t) (t:=t) .right0
    rw [he] at this
    omega
  rcases noCut h ne with u|⟨_,_,_,rfl,v,g⟩
  · cases u with
    | hit => exact (noK l).elim
  obtain ⟨rfl,rfl⟩ := selfOnly g
  cases v with
  | step d => cases d
  | k => exact ⟨_,rfl,rfl⟩

theorem selfPrefix (h : First t e s r i j m k)
    (st : Step rule (Q t) w) (path : Path rule w (stack (t ⋄ x) l))
    (tail : Tails (Q t) t (i+j) 0 l) (b : 0 < l.length) :
    Early (Q t) (t ⋄ x) ∧
    ∃ y n v, n+v<j ∧ Pass rule t x (l++s) y n ∧ Trail t r x y v := by
  obtain ⟨f,n,lt,g⟩ := threshold h st path tail (by have := h.innerLo;omega)
  refine ⟨f,?_⟩
  rcases peel g (by rw [List.length_append];have := h.innerLo;omega) with u|⟨_,_,_,rfl,v,z⟩
  · have eq := congrArg List.length (selfOnly u).1
    rw [List.length_cons,List.length_append] at eq
    have := h.innerLo
    exact False.elim (by omega)
  exact ⟨_,_,_,lt,v,z⟩

theorem exactK (h : First t e s r i j m k) (st : Step rule (Q t) w)
    (path : Path rule w (stack (t ⋄ (.k ⋄ t)) l))
    (tail : Tails (Q t) t (i+j) 0 l) (b : 2 ≤ l.length) :
    l.length=2 ∧ s.length=r.length ∧ Early (Q t) (t ⋄ (.k ⋄ t)) ∧
    ∃ y n, n+1<j ∧ Pass rule t (.k ⋄ t) (l++s) (y::r) n := by
  obtain ⟨f,_,_,_,lt,u,g⟩ := selfPrefix h st path tail (by omega)
  obtain ⟨y,rfl,rfl⟩ := viaK ⟨_,_,h.act⟩ g
  have cap := (upper h.least (by omega) u (finish g h.act)).1
  rw [List.length_append,List.length_cons] at cap
  have := h.innerLo
  exact ⟨by omega,by omega,f,_,_,lt,u⟩

theorem boundary (h : First t e s r i j m k) (st : Step rule (Q t) w)
    (path : Path rule w (t ⋄ (.k ⋄ t) ⋄ R (R t) ⋄ R t)) :
    s.length=r.length ∧ e.length=s.length+1 ∧ Early (Q t) (t ⋄ (.k ⋄ t)) ∧
    ∃ y n, n+1<j ∧ Pass rule t (.k ⋄ t) (R (R t)::R t::s) (y::r) n := by
  obtain ⟨_,eq,f,g⟩ := exactK (l:=[R (R t), R t]) h st path
    (tailRR h (Int.le_refl 0) (tailR h (Int.le_refl 0) .nil)) (Nat.le_refl _)
  exact ⟨eq,Nat.le_antisymm h.outerHi (by rw [eq];exact h.gain),f,g⟩

end FrontierResearch.SingleLinked1215

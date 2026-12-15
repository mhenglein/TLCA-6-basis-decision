import FrontierResearch.SingleLinked1215Successor

/-! An exit through the right child would make the same operand
immediately available at every live first slot, with a strict clock conflict. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleTimeBase renaming trans → passAlong

/-- The first slot can be followed as long as it remains live. -/
inductive Via (t : Raw) : Raw → Prop
  | root : Via t t
  | step {p x : Raw} : Step rule p x → Via t x → Via t p
  | pair {a b : Raw} : Live rule a → Via t a → Via t (.u ⋄ a ⋄ b)

/-- No cheaper neutral walk to this particular list. -/
def Before (q : Raw) (s : List Raw) (n : Nat) :=
  ∀ {l i}, i<n → EvenWalk q l s i → False

theorem descendVia (no : ¬Earn N) (free : ¬Encounter N) (le : i≤N)
    (u : Pass rule p q e s i) (low : s.length≤e.length+1)
    (clk : ahead p q) (z : Live rule (R q))
    (act : On rule q s m) (early : Before q s i)
    (path : Via t p) : ahead t q := by
  induction path generalizing i e with
  | root => exact clk
  | step d _ ih =>
    obtain ⟨_,rfl,v⟩ := needed d u
    exact ih (by omega) v low (hasty clk d) (fun lt w => early (by omega) w)
  | pair live _ ih =>
    cases casesPass u with
    | step d => exact (stuckU d).elim
    | @inner _ _ _ _ mid _ _ _ f g =>
      have h := (upper no (by omega) g act).1
      have y := upper no (by omega) f (.right g act)
      have l := y.1
      rw [List.length_cons] at l
      rcases Nat.lt_or_ge mid.length (e.length+2) with keep|keep
      · have c : Later rule _ _ := below clk (y.2 (by rw [List.length_cons];omega)).1
        intro _ _ act'
        exact ih (by omega) g (by omega) (weaken c) (fun lt w => early (by omega) w) act'
      apply False.elim
      apply level no free g (by omega) live (by omega) act
      rintro ⟨_,_,_,lt,w⟩
      exact early (by omega) w
    | @endBlock _ _ _ _ mid _ _ _ f w =>
      have h := walkUpper no (by omega) w act
      rcases Nat.lt_or_ge s.length (mid.length+1) with more|more
      · exact (early (by omega) ⟨_,_,w,by omega⟩).elim
      have c := (upper no (by omega) f (along w act)).2 (by omega)
      exact (noLate clk z (before fire c.1)).elim

/-- A shifted walk to q above a live chain can only take a pushed
exit. This pins down the *first element*, not just a length. -/
theorem forcePush (no : ¬Earn N) (free : ¬Encounter N) (le : n≤N)
    (w : EvenWalk q e s n) (act : On rule q s m)
    (delay : Later rule (t ⋄ q) (R q)) (path : Via t q) :
    (∀ l, s≠q::l) → False := by
  intro missing
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    have z : Live rule (R q) := by
      obtain ⟨_,_,v,_⟩ := w
      exact ⟨_,_,along v act⟩
    have c : ahead q q := evenAhead no free le w act
    obtain ⟨_,_,_,_,_,h⟩ := enters no free le w act
    rcases h with rfl|⟨j,rfl,u,low⟩
    · exact missing _ rfl
    have early : Before q s j := fun lt v => ih _ (by omega) (by omega) v
    exact strictReverse delay z (descendVia no free (by omega) u low c z act early path)


/-- At every second slot check that it cannot improve the selected
position. This suffices for the whole first-slot calculation. -/
inductive Lane (t : Raw) (N : Nat) : Raw → Prop
  | root : Lane t N t
  | step {p v : Raw} : Step rule p v → Lane t N v → Lane t N p
  | pair {a b : Raw} : Lane t N a → Fee t N b 0 → Lane t N (.u ⋄ a ⋄ b)

theorem inSlot (no : ¬Earn N) (limit : Fee t N b 0)
    (v : Trail t r (.u ⋄ a ⋄ b) e n) (lt : n<N) (len : r.length≤e.length)
    (act : On rule t r m) :
    (.u ⋄ a ⋄ b=t ∧ e=r) ∨
    ∃ y l u i j, e=y::l ∧ i+j<n ∧ Pass rule b (a ⋄ y) (R y::l) u i ∧
      l.length≤u.length ∧ Trail t r a (y::u) j := by
  rcases cut v with ⟨eq,rfl,_⟩|f|⟨_,_,_,rfl,f,w⟩
  · exact .inl ⟨eq,rfl⟩
  · rcases peel f (add len _) with g|⟨_,_,_,rfl,f,w⟩
    · apply False.elim
      have bound := underlying (t:=t) (p:=.u) (d:=0)
        (.base (by intro a;cases a) (Int.le_refl _)) no lt g act
      simp only [List.length_cons] at bound;omega
    cases casesPass f with
    | step d => cases d
    | u pass =>
      have h := (upper no (by omega) pass (.left (finish w act))).1
      rw [List.length_cons] at h
      exact .inr ⟨_,_,_,_,_,rfl,by omega,pass,by omega,w⟩
  have cap := limit (by omega) w act
  cases casesPass f with
  | step d => exact (nu d).elim
  | one =>
    apply False.elim
    simp only [List.length_cons] at cap len;omega

theorem laneBound (no : ¬Earn N) (h : Lane t N p) : Fee t N p 0 := by
  induction h with
  | root => exact underlying (plain _ (Int.le_refl _)) no
  | step d _ ih =>
    intro r e n m lt v act
    rcases Nat.lt_or_ge e.length r.length with l|l
    · omega
    rcases tick d v l with ⟨_,rfl,_⟩|⟨_,rfl,u⟩
    · omega
    exact ih (by omega) u act
  | pair _ limit ih =>
    intro r e n m lt v act
    rcases Nat.lt_or_ge e.length r.length with l|l
    · omega
    rcases inSlot no limit v lt l act with ⟨_,rfl⟩|⟨_,_,_,_,_,rfl,le,_,lo,g⟩
    · omega
    have cap := ih (by omega) g act
    simp only [List.length_cons] at cap ⊢;omega

theorem laneVia (no : ¬Earn N) (h : Lane t N p) (v : Trail t r p e n)
    (lt : n<N) (len : r.length≤e.length) (act : On rule t r m) : Via t p := by
  induction h generalizing e n with
  | root => exact .root
  | step d _ ih =>
    rcases tick d v len with ⟨rfl,_⟩|⟨_,rfl,g⟩
    · exact .root
    exact .step d (ih g (by omega) len)
  | pair _ limit ih =>
    rcases inSlot no limit v lt len act with ⟨eq,_⟩|⟨_,_,_,_,_,rfl,le,_,lo,g⟩
    · rw [eq];exact .root
    exact .pair ⟨_,_,finish g act⟩ (ih g (by omega)
      (by simp only [List.length_cons] at len ⊢;omega))

theorem lanePush (no : ¬Earn N) (path : Lane t N p)
    (v : Trail t r p (q::e) n) (lt : n<N) (len : r.length≤e.length+1)
    (act : On rule t r m) (clk : ahead p q) : ahead t q := by
  induction path generalizing n e with
  | root => exact clk
  | step d _ ih =>
    rcases tick d v (by rw [List.length_cons];omega) with ⟨rfl,_⟩|⟨_,rfl,u⟩
    · exact clk
    intro _ _ a
    exact ih u (by omega) len (hasty clk d) a
  | pair left limit ih =>
    rcases inSlot no limit v lt len act with ⟨eq,_⟩|⟨_,_,_,_,_,eq,le,f,lo,g⟩
    · rw [← eq];exact clk
    cases eq
    have cap := laneBound no left (by omega) g act
    have high := upper no (by omega) f (.left (finish g act))
    rw [List.length_cons] at cap
    have fast : ahead _ q :=
      weaken (below clk (high.2 (by rw [List.length_cons];omega)).1)
    intro _ _ a'
    exact ih g (by omega) (by omega) fast a'

theorem blockedLane (no : ¬Earn N) (free : ¬Encounter N)
    (le : i≤N) (w : EvenWalk q e s i) (act : On rule t r m)
    (delay : Later rule (t ⋄ q) (R q)) (path : Lane t N q)
    (v : Trail t r q s j) (lt : j<N) (len : r.length≤s.length) : False := by
  have h := finish v act
  have clk : ahead q q := evenAhead no free le w h
  have z : Live rule (R q) := by
    obtain ⟨_,_,g,_⟩ := w
    exact ⟨_,_,along g h⟩
  apply forcePush no free le w h delay (laneVia no path v lt len act)
  intro l eq
  subst s
  exact strictReverse delay z (lanePush no path v lt len act clk)

theorem noLane (h : Flat t e s r i j m k) (p : Lane t (i+j) (Q t)) : False := by
  obtain ⟨d,_,_,lt,w⟩ := h.direct
  have v : Trail t r (Q t) s (j+0) := .right h.inner .hit
  exact blockedLane h.least h.earlier (by omega) w h.act d p v
    (by omega) h.innerLo



theorem pathLane (d : Path rule p v) (h : Lane t N v) : Lane t N p := by
  induction d with
  | done => exact h
  | more s _ ih => exact .step s (ih h)

theorem pathFee {d : Int} (v : Path rule p q) (l : 0≤d) (h : Fee t N q d) :
    Fee t N p d := by
  induction v with
  | done => exact h
  | more s _ ih =>
    intro r e n m lt u act
    rcases Nat.lt_or_ge e.length r.length with a|a
    · omega
    rcases tick s u a with ⟨_,rfl,_⟩|⟨_,rfl,g⟩
    · omega
    exact ih h (by omega) g act

theorem oneFee (no : ¬Earn N) (b : Fee t N p 0) : Fee t N (.u ⋄ p) 1 := by
  intro r e n m lt u act
  rcases cut u with ⟨_,rfl,_⟩|g|⟨_,_,_,rfl,f,g⟩
  · omega
  · have z := underlying (t:=t) (p:=.u) (d:=0)
      (.base (by intro a;cases a) (Int.le_refl _)) no lt g act
    rw [List.length_cons] at z;omega
  have h := (upper no (by omega) f (finish g act)).1
  have k := b (by omega) g act
  omega

theorem doubleFee (no : ¬Earn N) (b : Fee t N p 0)
    (d : Path rule v (.u ⋄ p)) : Fee t N (Q v) 0 := by
  intro r e n m lt u act
  have y : Fee t N v 1 := pathFee d (by decide) (oneFee no b)
  rcases cut u with ⟨_,rfl,_⟩|g|⟨_,_,_,rfl,f,g⟩
  · omega
  · have x := y lt g act
    rw [List.length_cons] at x;omega
  have x := y (by omega) g act
  obtain ⟨_,_,z⟩ := SingleTwinLoop.drop d f
  cases casesPass z with
  | step h => exact (nu h).elim
  | one => simp only [List.length_cons] at x ⊢;omega

theorem liftLane (no : ¬Earn N) (h : Lane t N p) (d : Path rule v (.u ⋄ p)) :
    Lane t N (R v) :=
  pathLane (SingleSuffix.left d _) (.pair h (doubleFee no (laneBound no h) d))

def iterateU (t : Raw) : Nat → Raw
  | 0 => t
  | n+1 => R (.u ⋄ iterateU t n)

theorem forbidIterate (h : Flat t e s r i j m k) (d : Path rule (Q t) (iterateU t n)) :
    False := by
  have z : ∀ n, Lane t (i+j) (iterateU t n) := by
    intro a
    induction a with
    | zero => exact .root
    | succ a ih => exact liftLane h.least ih .done
  exact noLane h (pathLane d (z n))

theorem forbidSlot (h : Flat t e s r i j m k)
    (p : Path rule (Q t) (.u ⋄ t ⋄ b)) (z : Fee t (i+j) b 0) : False :=
  noLane h (pathLane p (.pair .root z))

theorem forbidRU (h : Flat t e s r i j m k)
    (p : Path rule (Q t) (R (.u ⋄ t))) : False :=
  forbidIterate h (n:=1) p

end FrontierResearch.SingleLinked1215

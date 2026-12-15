import FrontierResearch.SingleLinked1215Compare

/-! Nonnegative grades over a wall. A term of grade zero is still
blocked after any external argument. The floor matters for unary U. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

variable {d f : Nat}

inductive Fence (t : Raw) : Raw → Nat → Prop
  | base {p : Raw} : Wall t p → Fence t p 0
  | arg {p z : Raw} : Fence t p 0 → Fence t (p ⋄ z) 0
  | k {p : Raw} {d : Nat} : Fence t p d → Fence t (.k ⋄ p) (d+1)
  | u {p : Raw} {d : Nat} : Fence t p d → Fence t (.u ⋄ p) (d+1)
  | ap {p x : Raw} {d : Nat} :
      Fence t p (d+1) → Fence t x (d+1) → Fence t (p ⋄ x) d
  | pre {p q : Raw} {d : Nat} : Step rule p q → Fence t q d → Fence t p d
  | up {p : Raw} {d f : Nat} : Fence t p d → d≤f → Fence t p f

theorem covers (u : Fence t p d) (v : Mix t p q) : Fence t q d := by
  induction u generalizing q with
  | base h => exact .base (spread h v)
  | arg _ ih =>
    rcases forked v with h|⟨_,_,rfl,l,_⟩
    · exact .base (.core h)
    exact .arg (ih l)
  | k _ ih =>
    rcases forked v with h|⟨_,_,rfl,l,r⟩
    · exact .up (.base (.core h)) (Nat.zero_le _)
    rcases bareK l with rfl|g
    · exact .k (ih r)
    exact .up (.base (.arg (.core g))) (Nat.zero_le _)
  | u _ ih =>
    rcases forked v with h|⟨_,_,rfl,l,r⟩
    · exact .up (.base (.core h)) (Nat.zero_le _)
    rcases bareU l with rfl|g
    · exact .u (ih r)
    exact .up (.base (.arg (.core g))) (Nat.zero_le _)
  | ap _ _ left right =>
    rcases forked v with h|⟨_,_,rfl,l,r⟩
    · exact .up (.base (.core h)) (Nat.zero_le _)
    exact .ap (left l) (right r)
  | pre s _ ih =>
    rcases mixedStep s v with h|⟨_,g,f⟩
    · exact .up (.base (.core h)) (Nat.zero_le _)
    exact .pre g (ih f)
  | up _ le ih => exact .up (ih v) le

theorem inspect (h : Fence t p d) :
    Wall t p ∨ (∃ v x, p=v ⋄ x ∧ Fence t v 0) ∨
    (∃ x, p=.k ⋄ x ∧ 0<d ∧ Fence t x (d-1)) ∨
    (∃ x, p=.u ⋄ x ∧ 0<d ∧ Fence t x (d-1)) ∨
    (∃ v x, p=v ⋄ x ∧ Fence t v (d+1) ∧ Fence t x (d+1)) ∨
    ∃ q, Step rule p q ∧ Fence t q d := by
  induction h with
  | base g => exact .inl g
  | arg g => exact .inr (.inl ⟨_,_,rfl,g⟩)
  | k g => exact .inr (.inr (.inl ⟨_,rfl,Nat.zero_lt_succ _,g⟩))
  | u g => exact .inr (.inr (.inr (.inl ⟨_,rfl,Nat.zero_lt_succ _,g⟩)))
  | ap u v => exact .inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,u,v⟩))))
  | pre s g => exact .inr (.inr (.inr (.inr (.inr ⟨_,s,g⟩))))
  | up _ le ih =>
    rcases ih with g|g|⟨_,rfl,x,g⟩|⟨_,rfl,x,g⟩|⟨_,_,rfl,u,v⟩|⟨_,s,g⟩
    · exact .inl g
    · exact .inr (.inl g)
    · exact .inr (.inr (.inl ⟨_,rfl,by omega,.up g (by omega)⟩))
    · exact .inr (.inr (.inr (.inl ⟨_,rfl,by omega,.up g (by omega)⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,.up u (by omega),.up v (by omega)⟩))))
    exact .inr (.inr (.inr (.inr (.inr ⟨_,s,.up g le⟩))))

theorem atomFence (h : Fence t p d) (k : p=.k ∨ p=.u ∨ p=X) : Wall t p := by
  rcases inspect h with g|⟨_,_,eq,_⟩|⟨_,eq,_⟩|⟨_,eq,_⟩|⟨_,_,eq,_⟩|⟨_,s,_⟩
  · exact g
  all_goals rcases k with rfl|rfl|rfl <;> first | cases eq | cases s

theorem guardK (h : Fence t (.k ⋄ a) d) :
    Wall t (.k ⋄ a) ∨ (0<d ∧ Fence t a (d-1)) := by
  rcases inspect h with g|⟨_,_,eq,w⟩|⟨_,eq,k⟩|⟨_,eq,_⟩|⟨_,_,eq,w,_⟩|⟨_,s,_⟩
  · exact .inl g
  · cases eq;exact .inl (.arg (atomFence w (.inl rfl)))
  · cases eq;exact .inr k
  · cases eq
  · cases eq;exact .inl (.arg (atomFence w (.inl rfl)))
  exact (stuckK s).elim

theorem guardU (h : Fence t (.u ⋄ a) d) :
    Wall t (.u ⋄ a) ∨ (0<d ∧ Fence t a (d-1)) := by
  rcases inspect h with g|⟨_,_,eq,w⟩|⟨_,eq,_⟩|⟨_,eq,k⟩|⟨_,_,eq,w,_⟩|⟨_,s,_⟩
  · exact .inl g
  · cases eq;exact .inl (.arg (atomFence w (.inr (.inl rfl))))
  · cases eq
  · cases eq;exact .inr k
  · cases eq;exact .inl (.arg (atomFence w (.inr (.inl rfl))))
  exact (nu s).elim

theorem guardPair (h : Fence t (.u ⋄ a ⋄ b) d) :
    Wall t (.u ⋄ a ⋄ b) ∨ (Fence t a d ∧ Fence t b (d+1)) := by
  rcases inspect h with g|⟨_,_,eq,w⟩|⟨_,eq,_⟩|⟨_,eq,_⟩|⟨_,_,eq,w,v⟩|⟨_,s,_⟩
  · exact .inl g
  · cases eq
    rcases guardU w with g|⟨l,_⟩
    · exact .inl (.arg g)
    exact (Nat.lt_irrefl _ l).elim
  · cases eq
  · cases eq
  · cases eq
    rcases guardU w with g|⟨_,k⟩
    · exact .inl (.arg g)
    exact .inr ⟨k,v⟩
  exact (stuckU s).elim


theorem fenceR (h : Fence t x d) : Fence t (R x) d :=
  .ap (.up h (by omega)) (.up (.ap (.up h (Nat.le_succ _)) (.up h (Nat.le_succ _)))
    (Nat.le_succ _))

theorem fenceStep (s : Step rule p q) (h : Fence t p d) :
    Wall t p ∨ Fence t q d := by
  induction s generalizing d with
  | k =>
    rcases inspect h with g|⟨_,_,eq,w⟩|⟨_,eq,_⟩|⟨_,eq,_⟩|⟨_,_,eq,w,_⟩|⟨_,v,f⟩
    · exact .inl g
    · cases eq
      rcases guardK w with g|⟨l,_⟩
      · exact .inl (.arg g)
      exact (Nat.lt_irrefl _ l).elim
    · cases eq
    · cases eq
    · cases eq
      rcases guardK w with g|⟨_,k⟩
      · exact .inl (.arg g)
      exact .inr k
    cases SingleSuffix.unique v .k;exact .inr f
  | u =>
    rcases inspect h with g|⟨_,_,eq,w⟩|⟨_,eq,_⟩|⟨_,eq,_⟩|⟨_,_,eq,w,z⟩|⟨_,v,f⟩
    · exact .inl g
    · cases eq
      rcases guardPair w with g|⟨l,r⟩
      · exact .inl (.arg g)
      exact .inr (.up (.arg (.ap r (.up (.arg l) (Nat.zero_le _)))) (Nat.zero_le _))
    · cases eq
    · cases eq
    · cases eq
      rcases guardPair w with g|⟨l,r⟩
      · exact .inl (.arg g)
      exact .inr (.ap (.ap r (.up (.ap l z) (by omega))) (fenceR z))
    cases SingleSuffix.unique v fire;exact .inr f
  | left s ih =>
    rcases inspect h with g|⟨_,_,eq,w⟩|⟨_,eq,_⟩|⟨_,eq,_⟩|⟨_,_,eq,w,z⟩|⟨_,v,f⟩
    · exact .inl g
    · cases eq
      rcases ih w with g|u
      · exact .inl (.arg g)
      exact .inr (.up (.arg u) (Nat.zero_le _))
    · cases eq;cases s
    · cases eq;cases s
    · cases eq
      rcases ih w with g|u
      · exact .inl (.arg g)
      exact .inr (.ap u z)
    cases SingleSuffix.unique v (.left s);exact .inr f

theorem activeStep (g : On rule p [] n) : p=X ∨ ∃ q, Step rule p q := by
  rcases classify rule p with ⟨_,_,v⟩ | ⟨_,s⟩ | head
  · exact .inl (neutralOnly v g).1
  · exact .inr ⟨_,s⟩
  cases head with
  | k | u => cases g
  | k1 => exact (idleK g).elim
  | u1 =>
    rcases parts g with f|⟨_,_,_,_,p,_⟩
    · cases f
    cases p with | step s => cases s
  | u2 => exact (idleU g).elim

theorem fenceArgs (h : Fence t p 0) (e : List Raw) : Fence t (stack p e) 0 := by
  induction e generalizing p with
  | nil => exact h
  | cons _ _ ih => exact ih (.arg h)

theorem wallBudget (first : Step rule (Q t) q) (later : Fence t q 0)
    (ih : ∀ {v i}, i<n → Fence t v 0 → On rule v [] i → False)
    (b : Wall t p) (u : On rule (stack p e) [] n) : False := by
  induction b generalizing e with
  | core v =>
    obtain ⟨x,s,h,rfl⟩ := unfoldFall v
    obtain ⟨_,d,l⟩ := start first h
    rw [← stack_append] at u
    obtain ⟨_,rfl,a⟩ := take (stack_step d _) u
    exact ih (by omega) (fenceArgs (covers later l) _) a
  | @arg v a _ same => exact same (e:=a::e) u
  | k w _ =>
    cases e with
    | nil => exact idleK u
    | cons _ l =>
      obtain ⟨_,rfl,a⟩ := take (stack_step .k l) u
      exact ih (by omega) (fenceArgs (.base w) _) a
  | u w _ =>
    cases e with
    | nil => exact idleU u
    | cons _ l =>
      obtain ⟨_,rfl,a⟩ := take (stack_step fire l) u
      exact ih (by omega) (fenceArgs (.base (.arg (.arg w))) _) a
  | step s w _ =>
    obtain ⟨_,rfl,a⟩ := take (stack_step s _) u
    exact ih (by omega) (fenceArgs (.base w) _) a

theorem barricade (first : Step rule (Q t) q) (later : Fence t q 0)
    (h : Fence t p 0) (u : On rule p [] n) : False := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    have cut : Wall t p → False := fun wall =>
      wallBudget first later (fun lt g a => ih _ lt g a) wall (e:=[]) u
    rcases activeStep u with rfl|⟨_,s⟩
    · exact cut (atomFence h (.inr (.inr rfl)))
    rcases fenceStep s h with w|f
    · exact cut w
    obtain ⟨_,rfl,a⟩ := take s u
    exact ih _ (by omega) f a

theorem mayEscape (v : Live rule (Q t)) (s : Step rule (Q t) q) : ¬ Fence t q 0 := by
  obtain ⟨_,_,a⟩ := v
  exact fun h => barricade s h (fenceArgs (.base (.core .root)) _) (SingleTwinSim.pack a)


/-- This transfer is needed only at the weaker d+1 bound. -/
theorem raiseFence (no : ¬Earn N) (le : n≤N)
    (v : Pass rule p x e r n) (act : On rule x r m) (gain : r.length≤e.length)
    (g : Fence t x d) : Fence t (p ⋄ x) (d+1) := by
  induction n using Nat.strongRecOn generalizing p x e r m d with
  | ind n ih =>
    cases casesPass v with
    | step s w => exact .pre (.left s) (ih _ (by omega) (by omega) w act gain g)
    | k => exact .k g
    | u => exact .u g
    | one =>
      apply False.elim
      simp only [List.length_cons] at gain
      omega
    | inner f w =>
      have hb := (upper no (by omega) f (.right w act)).1
      have ha := (upper no (by omega) w act).1
      rw [List.length_cons] at hb
      have child := ih _ (by omega) (by omega) w act (by omega) g
      have head := ih _ (by omega) (by omega) f (.right w act)
        (by rw [List.length_cons];omega) child
      exact .pre fire (.ap head (.up (fenceR g) (by omega)))
    | endBlock f w =>
      have h := walkUpper no (by omega) w act
      exact .pre fire (ih _ (by omega) (by omega) f (along w act) (by omega) (fenceR g))

theorem noInnerWall (no : ¬Earn N) (le : i≤N)
    (clear : ∀ {q}, Step rule (.u ⋄ a ⋄ b ⋄ t) q → ¬Fence t q 0)
    (v : Pass rule b (a ⋄ t) (R t::e) s i) (act : On rule (a ⋄ t) s m)
    (gain : s.length≤e.length+1) : ¬ Fence t (a ⋄ t) 0 :=
  fun g => clear fire (.ap (raiseFence no le v act gain g)
    (.up (.base (.core (.feed .root))) (Nat.zero_le _)))

/-- A grade-zero certificate beyond the unary wall test. -/
theorem extra (t : Raw) : Fence t (Q (.u ⋄ Q t)) 0 :=
  .ap (.u (.base (.core .root))) (.u (.base (.core .root)))

end FrontierResearch.SingleLinked1215

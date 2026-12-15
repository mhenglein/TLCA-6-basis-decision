import FrontierResearch.SingleLinked1215Flat

/-! Rigidity on a certified input. The unary action can be uniform over
all terms even though the pass is known for only one operand list. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleArity renaming trans → chase

/-- The operators built without a terminal choice or a partially
applied head. Steps can hide discarded, arbitrary subterms. -/
inductive Plain : Raw → Prop
  | k : Plain .k
  | u : Plain .u
  | step {p q : Raw} : Step rule p q → Plain q → Plain p
  | pair {a b : Raw} : Plain a → Plain b → Plain (.u ⋄ a ⋄ b)

theorem plainDead (h : Plain p) : ¬ Live rule p := by
  induction h with
  | k => exact noK
  | u => exact noU
  | step d _ ih => exact no_move d ih
  | pair _ _ f g => exact no_ap (no_ap noU f) g

theorem plainStep (h : Plain p) (v : Path rule p q) : Plain q := by
  induction v with
  | done => exact h
  | more d _ ih =>
    cases h with
    | k | u => cases d
    | step s y => cases SingleSuffix.unique s d; exact ih y
    | pair => exact (stuckU d).elim

theorem plainFirst (h : Plain (.u ⋄ a ⋄ b)) : Plain a := by
  cases h with
  | step s => exact (stuckU s).elim
  | pair f _ => exact f

theorem notPlainR (h : Path rule p (.k ⋄ x) ∨ Path rule p (.u ⋄ x))
    (a : Live rule x) : ¬ Plain (R p) := by
  intro g
  rcases h with d|d
  · exact plainDead (plainStep g (chase (SingleSuffix.left d _) (.more .k .done))) a
  exact plainDead (plainFirst (plainStep g (SingleSuffix.left d _))) a

theorem plainOnPeak (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i+j<N) (f : Pass rule p y e s i) (hi : e.length=s.length+1)
    (g : Peak x y s r j) (a : On rule x r m) : Plain p := by
  induction i using Nat.strongRecOn generalizing p y x e s r j m with
  | ind i ih =>
    have act := summit g a
    cases casesPass f with
    | step d v => exact .step d (ih _ (by omega) (by omega) v hi g a)
    | k => exact .k
    | u => exact .u
    | one => apply False.elim; simp only [List.length_cons] at hi;omega
    | inner v u =>
      have h := (upper no (by omega) v (.right u act)).1
      rw [List.length_cons] at h
      have k := (upper no (by omega) u act).1
      have z := (peaks no free).1 (by omega) u act (by omega)
      -- Recurse on the receiver with its own new target and continuation.
      exact .pair (ih _ (by omega) (by omega) u (by omega) g a)
        (ih _ (by omega) (by omega) v (by rw [List.length_cons];omega) z act)
    | endBlock v w =>
      have h := (upper no (by omega) v (along w act)).1
      have k := walkUpper no (by omega) w act
      exact (free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,w,by omega⟩,g,a⟩).elim


/-- A single primitive works on all inputs, including inputs unrelated
to this particular pass. The reduced pass retains the original lists. -/
def Acts (p f : Raw) := ∀ t, Path rule (p ⋄ t) (f ⋄ t)

def Canon (p y : Raw) (e s : List Raw) (n : Nat) :=
  ∃ f k, (f=.k ∨ f=.u) ∧ Acts p f ∧ k≤n ∧ Pass rule f y e s k

theorem canonStep (d : Step rule p q) (v : Canon q y e s i) : Canon p y e s (i+1) := by
  obtain ⟨_,_,h,l,k,g⟩ := v
  exact ⟨_,_,h,fun t => .more (.left d) (l t),by omega,g⟩

theorem passesK (v : Pass rule .k y (z::e) s i) : e=s := by
  cases casesPass v with
  | step d => cases d
  | k => rfl

theorem canonPair (h : Canon a y e s i) (d : Acts b .k) (j : Nat) :
    Canon (.u ⋄ a ⋄ b) y e s (j+i+1) := by
  obtain ⟨_,_,p,l,k,g⟩ := h
  have v : ∀ t, Path rule (.u ⋄ a ⋄ b ⋄ t) (a ⋄ t) :=
    fun t => .more fire (chase (SingleSuffix.left (d _) _) (.more .k .done))
  exact ⟨_,_,p,fun t => chase (v t) (l t),by omega,g⟩

theorem canonUnary (h : Canon a y e s i) : Unary a y := by
  obtain ⟨f,_,g,h,_⟩ := h
  rcases g with rfl|rfl
  · exact .inl (h _)
  exact .inr (h _)

theorem noUpperU (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i+j+k<N) (f : Pass rule .u p (R y::e) l i)
    (len : l.length=e.length) (g : Peak y p l s j)
    (w : Peak x y s r k) (act : On rule x r m) (stop : ¬Plain (R y)) : False := by
  cases casesPass f with
  | step d => cases d
  | u v =>
    have z := (peaks no free).2 (by omega) g w act
    rw [List.length_cons,List.length_cons] at len
    exact stop (plainOnPeak no free (by omega) v (by rw [List.length_cons];omega) z act)

/-- A K action built entirely from head steps and pairs of K actions.
This stronger invariant will also determine the lists of every pass. -/
inductive KForm : Raw → Prop
  | k : KForm .k
  | step {p q : Raw} : Step rule p q → KForm q → KForm p
  | pair {a b : Raw} : KForm a → KForm b → KForm (.u ⋄ a ⋄ b)

theorem formActs (u : KForm p) : Acts p .k := by
  induction u with
  | k => exact fun _ => .done
  | step d _ ih => exact fun t => .more (.left d) (ih t)
  | pair _ _ left right =>
    exact fun t => .more fire (chase (SingleSuffix.left (right _) _) (.more .k (left t)))

theorem formPeel (f : KForm p) (w : Pass rule p x e s i) : ∃ z, e=z::s := by
  induction f generalizing e s i x with
  | k =>
    cases casesPass w with
    | step d => cases d
    | k => exact ⟨_,rfl⟩
  | step d _ ih =>
    obtain ⟨_,_,w'⟩ := needed d w
    exact ih w'
  | pair _ d left right =>
    cases casesPass w with
    | step st => exact (stuckU st).elim
    | inner u v =>
      obtain ⟨_,eq⟩ := right u
      cases eq
      exact left v
    | endBlock u _ => exact (excludes ⟨_,formActs d _⟩ u).elim

def StrongCanon (p y : Raw) (e s : List Raw) (n : Nat) :=
  ∃ f k, (f=.k ∨ f=.u) ∧ Acts p f ∧ k≤n ∧ Pass rule f y e s k ∧ (f=.k → KForm p)

theorem forgetCanon (h : StrongCanon p y e s i) : Canon p y e s i := by
  obtain ⟨_,_,op,c,le,u,_⟩ := h
  exact ⟨_,_,op,c,le,u⟩

theorem strongUniform (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i+j<N) (f : Pass rule p y e s i) (hi : e.length=s.length+1)
    (g : Peak x y s r j) (a : On rule x r m) (stop : ¬Plain (R y)) :
    StrongCanon p y e s i := by
  induction i using Nat.strongRecOn generalizing p y x e s r j m with
  | ind i ih =>
    have act := summit g a
    cases casesPass f with
    | step d v =>
      obtain ⟨_,_,op,c,le,u,z⟩ := ih _ (by omega) (by omega) v hi g a stop
      exact ⟨_,_,op,fun t => .more (.left d) (c t),by omega,u,fun eq => .step d (z eq)⟩
    | k => exact ⟨_,_,.inl rfl,fun _ => .done,Nat.le_refl _,f,fun _ => .k⟩
    | u => exact ⟨_,_,.inr rfl,fun _ => .done,Nat.le_refl _,f,fun eq => nomatch eq⟩
    | one => apply False.elim; simp only [List.length_cons] at hi;omega
    | inner v u =>
      have h := (upper no (by omega) v (.right u act)).1
      rw [List.length_cons] at h
      have k := (upper no (by omega) u act).1
      have z := (peaks no free).1 (by omega) u act (by omega)
      have first := ih _ (by omega) (by omega) u (by omega) g a stop
      have safe := notPlainR (canonUnary (forgetCanon first)) ⟨_,_,act⟩
      obtain ⟨_,_,op,d,c,b,kform⟩ := ih _ (by omega) (by omega) v
        (by rw [List.length_cons];omega) z act safe
      rcases op with rfl|rfl
      · cases passesK b
        obtain ⟨_,_,op',acts,le',v',form⟩ := first
        exact ⟨_,_,op',fun t => .more fire (chase (SingleSuffix.left (d _) _)
          (.more .k (acts t))),by omega,v',fun eq => .pair (form eq) (kform rfl)⟩
      exact (noUpperU no free (by omega) b (by omega) z g a stop).elim
    | endBlock v w =>
      have h := (upper no (by omega) v (along w act)).1
      have k := walkUpper no (by omega) w act
      exact (free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,w,by omega⟩,g,a⟩).elim


theorem uniform (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i+j<N) (f : Pass rule p y e s i) (hi : e.length=s.length+1)
    (g : Peak x y s r j) (a : On rule x r m) (stop : ¬Plain (R y)) :
    Canon p y e s i :=
  forgetCanon (strongUniform no free lt f hi g a stop)

theorem pathWall (p : Path rule v w) (u : Wall t w) : Wall t v := by
  induction p with
  | done => exact u
  | more d _ ih => exact .step d (ih u)

theorem uniformSquare (no : ¬Earn N) (free : ¬Encounter N)
    (le : n≤N) (v : Pass rule p t e r n) (a : On rule t r m)
    (hi : e.length=r.length+1) (c : ahead p t)
    (z : Live rule (R t)) (h : Clear t p) : Canon p t e r n := by
  induction n using Nat.strongRecOn generalizing p e with
  | ind n ih =>
    cases casesPass v with
    | step d u =>
      exact canonStep d (ih _ (by omega) (by omega) u hi (hasty c d) (clearNext h d))
    | k => exact ⟨_,_,.inl rfl,fun _ => .done,Nat.le_refl _,v⟩
    | u => exact ⟨_,_,.inr rfl,fun _ => .done,Nat.le_refl _,v⟩
    | one => apply False.elim; simp only [List.length_cons] at hi; omega
    | @inner a' b' _ _ _ _ _ _ f g =>
      have b := upper no (by omega) f (.right g a)
      have l := b.1
      rw [List.length_cons] at l
      have g' := (upper no (by omega) g a).1
      have pa := (peaks no free).1 (by omega) g a (by omega)
      have y : After rule _ _ := (b.2 (by rw [List.length_cons];omega)).1
      have un := noInnerWall no (by omega) h f (.right g a) (by omega)
      have first := ih _ (by omega) (by omega) g (by omega)
        (weaken (below c y)) (fun d w => un (.pre d w))
      have safe := notPlainR (canonUnary first) ⟨_,_,a⟩
      obtain ⟨_,_,op,d,_,u⟩ := uniform no free (by omega) f
        (by rw [List.length_cons];omega) pa a safe
      rcases op with rfl|rfl
      · cases passesK u
        exact canonPair first d _
      have blocked : Wall t (.u ⋄ (a' ⋄ t) ⋄ R t) := .u (.core (.feed .root))
      apply False.elim
      apply h fire
      have path := SingleSuffix.left (d (a' ⋄ t)) (R t)
      exact .base (pathWall path blocked)
    | endBlock f w =>
      have l := walkUpper no (by omega) w a
      have b := (upper no (by omega) f (along w a)).2 (by omega)
      exact (noLate c z (before fire b.1)).elim

theorem defectUniform (no : ¬Earn N) (free : ¬Encounter N)
    (live : Live rule (R t)) {o : List Raw} (h : Defect t a b N e s r l o i j k) :
    ∃ d, (d=.k ∨ d=.u) ∧ Acts a d := by
  obtain ⟨_,_,_,le,g,len,u⟩ := h.finish
  obtain ⟨_,_,op,d,_⟩ := uniformSquare no free (Nat.le_of_lt le) g u len (weaken h.fast)
    live (fun y f => h.openHead (.pre y f))
  exact ⟨_,op,d⟩

end FrontierResearch.SingleLinked1215

import FrontierResearch.SingleLinked1215Bare

/-! Neutral passage before one or more uniform maxima. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


theorem bandCanon (no : ¬Earn N) (free : ¬Encounter N) (le : i+j<N)
    (u : Pass rule p v e s i) (eq : e.length=s.length+1)
    (g : Band t r v l s j) (d : On rule t r m) : Canon p v e s i := by
  obtain ⟨_,h,live⟩ := bandUnary g
  obtain ⟨_,_,_,_,lt,k,a⟩ := bandPeak g d
  exact uniform no free (by omega) u eq k a (notPlainR h (live d))

theorem neutralBand (no : ¬Earn N) (free : ¬Encounter N) (quiet : Calm t N)
    (le : i+j<N) (u : Pass rule p v (l++w::e) s i) (eq : (l++w::e).length=s.length)
    (g : Band t r v l s j) (d : On rule t r m)
    (wall : Wall t w) (clear : ¬Fence t (stack (p ⋄ v) l ⋄ w) 0) :
    After rule (R t) (stack (p ⋄ v) l ⋄ w) → Landing t (stack (p ⋄ v) l ⋄ w) e r (i+j) m := by
  intro fast
  generalize cost : i+j=n
  induction n using Nat.strongRecOn generalizing p v w e r s l i j m with
  | ind n ih =>
    have next : BandInduction t n := by
      intro p v w l e s r i j m b f a z y h c fast
      exact ih _ b (by omega) f a z y h c fast rfl
    subst n
    have orig := u
    generalize shape : l++w::e=ls at u
    cases casesPass u with
    | step a f =>
      subst ls
      have st := Step.left (stack_step (.left a (r:=v)) l) (r:=w)
      have land := next (by omega) f eq g d wall (fun bad => clear (.pre st bad)) (quickStep fast st)
      rw [Nat.add_right_comm]
      exact oneLanding st land
    | k | one =>
      apply False.elim
      rw [shape] at eq
      simp only [List.length_cons] at eq
      omega
    | u => exact bareBand no free le next orig eq g d wall clear fast
    | @inner c b _ _ mid _ n' k' f h =>
      subst ls
      have act := bandOn g d
      have a := (upper no (by omega) f (.right h act)).1
      have z := (upper no (by omega) h act).1
      rw [List.length_cons] at a
      have st := Step.left (stack_step (fire (a:=c) (b:=b) (t:=v)) l) (r:=w)
      rw [Nat.add_right_comm (n'+k') 1 j, Nat.add_assoc n' k' j]
      apply oneLanding st
      by_cases hi : mid.length=s.length+1
      · have b' := (peaks no free).1 (by omega) h act hi
        have model := bandCanon no free (by omega) h hi g d
        exact next (l:=R v::l) (by omega) f
          (by simp only [List.cons_append,List.length_cons];omega)
          (.add b' (modeled model) g) d wall (fun bad => clear (.pre st bad)) (quickStep fast st)
      have perm := Pending.neutral h (by omega) g d
      have peak := (peaks no free).1 (by omega) f (.right h act)
        (by rw [List.length_cons];omega)
      obtain ⟨_,eq',fold⟩ := cancelPrefix no free quiet (by omega) peak perm wall (quickStep fast st)
        (fun bad => clear (.pre st (.base bad)))
      rw [eq'] at h
      apply extendLanding fold
      exact next (by omega) h (eq' ▸ show mid.length=s.length by omega) g d wall
        (fun bad => clear (.pre st (foldFence fold bad))) (quickFold (quickStep fast st) fold)
    | @endBlock c b _ _ _ _ _ _ f h =>
      subst ls
      have st := Step.left (stack_step (fire (a:=c) (b:=b) (t:=v)) l) (r:=w)
      rw [Nat.add_right_comm]
      exact oneLanding st (endBand no free (by omega) f h eq g (tailItself l) d wall
        (fun bad => clear (.pre st (.base bad))))


theorem clearDescent (live : Live rule (Q t)) (g : Fold x p e s n)
    (start : p=Q t ∨ ¬Fence t p 0) : x=Q t ∨ ¬Fence t x 0 := by
  induction g with
  | here => exact start
  | step d _ ih =>
    apply ih
    rcases start with h|h
    · subst_vars
      exact .inr (mayEscape live d)
    exact .inr (fun bad => h (.pre d bad))
  | @lift v _ _ _ _ _ _ _ _ ih =>
    rcases ih start with h|h
    · unfold R Q at h
      injection h with a b
      subst t
      exact ((bigger (p:=v) (Nat.le_refl _)).1 b.symm).elim
    exact .inr (fun bad => h (fenceR bad))
  | join _ _ a b => exact b (a start)

theorem bandFromLoss {f : Raw} {o : List Raw} {d u c : Nat}
    (no : ¬Earn N) (free : ¬Encounter N) (quiet : Calm t N)
    (le : n<N) (live : Live rule (Q t)) (h : AtLoss t p a b f e l o r n d u c)
    (clear : p ⋄ t=Q t ∨ ¬Fence t (p ⋄ t) 0) (act : On rule t r m) :
    ahead p t → Landing t (p ⋄ t) e r n m := by
  intro fast
  have safe := clearDescent live h.descent clear
  have ne : b ⋄ (a ⋄ t) ⋄ R t ≠ Q t := by
    intro eq
    unfold Q at eq
    injection eq with _ v
    exact (bigger (p:=t) (Nat.le_refl _)).2.1 v.symm
  have cost := h.cost
  have l' : u+c<N := by omega
  have peak := (peaks no free).1 (by omega) h.finish act h.top
  rw [cost]
  exact extendLanding h.descent
    (neutralBand no free quiet (l:=[]) l' h.receiver (Eq.symm h.length)
      (.one peak (lossShape h)) act (Wall.core (.feed .root)) (safe.resolve_left ne) (quickFold fast h.descent))


theorem landFlat (h : Flat t e s r i j m k) (quiet : Shield (i+j)) :
    ∃ x o n c, n+c=j ∧ Path rule x (.u ⋄ t) ∧ Fold (R x) (Q t) s o n ∧
      On rule (R x) o (c+m) := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := balanceFlat h
  have live : Live rule (Q t) := ⟨_,_,.right h.inner h.act⟩
  have := stepsCost h.outer
  have calm : Calm t (i+j) := quiet (by omega) h.inner h.equal h.act h.clock ⟨_,_,.right h.outer (.right h.inner h.act)⟩
  rcases bandFromLoss h.least h.earlier calm (by omega) live g (.inl rfl) h.act h.clock with
    v|⟨_,_,_,_,cost,path,u,a⟩
  · exact (noFoldReturn h v .done).elim
  rcases path with p|p
  · exact (backK h u p).elim
  exact ⟨_,_,_,_,cost,p,u,a⟩

theorem turnFlat (h : Flat t e s r i j m k) (quiet : Shield (i+j)) :
    Turning t (Q (.u ⋄ t)) (R (.u ⋄ t)) (i+j) := by
  obtain ⟨_,_,_,_,le,path,g,act⟩ := landFlat h quiet
  have missing := fun p => noLane h (pathLane p (liftLane h.least .root path))
  obtain ⟨_,_,_,_,_,_,_,_,lt,_,z⟩ :=
    foldPrice h g (by omega) act missing (prepareR (pack path))
  exact turn h.least h.earlier (by omega) z ⟨_,_,h.act⟩ (guardReceiver t)

/-- No restriction to a terminal neutral receiver. A prior contact
between a neutral walk and a pending pass is an explicit alternative. -/
def TurningTest :=
  (∀ {t x e s r l i j m k n}, Junction t x e s r l i j m k n →
    Tip t l k (i+j) →
    (∀ d, Under (.u ⋄ d) t → Live rule d → ¬Turning d t (.u ⋄ d ⋄ t) (i+j))) ∧
  (∀ {t e s r i j m k}, Flat t e s r i j m k →
    ¬Contact (i+j) ∧ ¬Turning t (Q (.u ⋄ t)) (R (.u ⋄ t)) (i+j))

theorem byTurning (test : TurningTest) : ∀ N, ¬Earn N := by
  apply noPaidPair
  refine ⟨test.1,?_⟩
  intro _ _ _ _ _ _ _ _ h _
  exact (test.2 h).2 (turnFlat h (quietShield (test.2 h).1))

end FrontierResearch.SingleLinked1215

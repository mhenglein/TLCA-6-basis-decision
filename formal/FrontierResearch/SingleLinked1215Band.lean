import FrontierResearch.SingleLinked1215Prefix

/-! How a terminal pass acts on a sequence of uniform maxima. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


theorem tripleLeft (h : Path rule x (.k ⋄ t) ∨ Path rule x (.u ⋄ t))
    (g : Walk rule a b x tri thd e s i) (len : s.length=e.length+1) :
    s=Q x::e ∧ i=0 := by
  have drop : ∀ {v e s i}, Pass rule x v e s i → s.length=e.length+1 := by
    intro v e s i d
    rcases h with k|u
    · exact (excludes ⟨_,k⟩ d).elim
    obtain ⟨_,_,f⟩ := SingleTwinLoop.drop u d
    cases casesPass f with
    | step z => exact (nu z).elim
    | one => rfl
  cases g with
  | left v => cases v;exact ⟨rfl,rfl⟩
  | right u v =>
    have := drop u
    cases v with
    | left v =>
      cases v
      apply False.elim
      rw [List.length_cons] at len
      omega
    | right g f =>
      cases f
      have := drop g
      apply False.elim
      omega

theorem telescope (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j≤N) (u : Peak v p (z::(l++e)) s i)
    (g : Band t r v l s j) (d : On rule t r m) :
    Peak t (stack (p ⋄ z) l) e r (i+j) := by
  induction g generalizing p z i with
  | one h =>
    exact (peaks no free).2 (by omega) u h d
  | add cert _ g ih =>
    have cut := (peaks no free).2 (by omega) u cert (bandOn g d)
    rw [← Nat.add_assoc]
    exact ih (by omega) cut

/-- Two ordinary maxima after the loss of one through the triple.
The first joins on the square, then the prefix joins on z. -/
theorem offLeft {s' : List Raw} (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j+k≤N) (u : Peak (R v) p (z::(l++e)) s i)
    (h : Peak y v (Q v::s) s' j) (g : Band t r y l s' k) (d : On rule t r m) :
    Peak t (stack (p ⋄ z) l) e r (i+j+k) := by
  cases g with
  | one w =>
    have first := (peaks no free).2 (by omega) h w d
    rw [Nat.add_assoc]
    exact (peaks no free).2 (by omega) u first d
  | @add c y' _ l' _ _ _ w _ y =>
    have first := (peaks no free).2 (by omega) h w (bandOn y d)
    have second := (peaks no free).2 (by omega) u first (bandOn y d)
    rw [← Nat.add_assoc, Nat.add_assoc i j]
    exact telescope no free (z:=R y') (l:=l') (p:=p ⋄ z) (by omega) second y d

/-- The second outcome retains the time left to activate the triple.
The original term of that triple can still have head steps. -/
def Landing (t p : Raw) (e r : List Raw) (n m : Nat) :=
  Fold t p e r n ∨ ∃ v l i j, i+j=n ∧
    (Path rule v (.k ⋄ t) ∨ Path rule v (.u ⋄ t)) ∧
    Fold (R v) p e l i ∧ On rule (R v) l (j+m)

theorem extendLanding (h : Fold q p e l i) (u : Landing t q l r j m) :
    Landing t p e r (i+j) m := by
  rcases u with g|⟨_,_,_,_,eq,d,v,a⟩
  · exact .inl (.join h g)
  exact .inr ⟨_,_,_,_,by omega,d,.join h v,a⟩

theorem oneLanding (h : Step rule p q) (u : Landing t q e r i m) :
    Landing t p e r (i+1) m := by
  rw [Nat.add_comm]
  exact extendLanding (.step h .here) u

inductive SameTail : List Raw → List Raw → Prop
  | nil : SameTail [] []
  | cons {a b : Raw} {l : List Raw} : SameTail (a::l) (b::l)

theorem tailItself (l : List Raw) : SameTail l l := by
  cases l with
  | nil => exact .nil
  | cons => exact .cons

theorem endBand {o l' : List Raw} (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j+k≤N) (u : Pass rule p (R v) (l++w::e) o i)
    (h : Walk rule a b v tri thd o s j) (eq : (l++w::e).length=s.length)
    (g : Band t r v l' s k) (rel : SameTail l l') (d : On rule t r m)
    (wall : Wall t w) (clear : ¬Wall t (stack (p ⋄ R v) l ⋄ w)) :
    Landing t (stack (p ⋄ R v) l ⋄ w) e r (i+j+k) m := by
  obtain ⟨_,un,_⟩ := bandUnary g
  have active := bandOn g d
  have high := (upper no (by omega) u (along h active)).1
  have low := walkUpper no (by have := stepsCost u;omega) h active
  have ne : o.length≠s.length := fun a => unaryNoWalk ⟨_,_,h,a⟩ active un
  obtain ⟨rfl,rfl⟩ := tripleLeft un h (by omega)
  have top := (peaks no free).1 (by omega) u (.left active) (by omega)
  cases g with
  | one v c =>
    cases rel
    have f := (press no free (by omega) top (.left active) wall).resolve_left clear
    exact .inr ⟨_,_,_,_,by omega,c,f,.left active⟩
  | add cert _ g =>
    cases rel
    have fst := offLeft no free (by omega) top cert g d
    have f := (press no free (by omega) fst d wall).resolve_left clear
    rw [Nat.add_zero,← Nat.add_assoc]
    exact .inl f


theorem terminalBand {l' : List Raw} (no : ¬Earn N) (free : ¬Encounter N) (le : i+k≤N)
    (u : TakesEnd v (l++w::e) s p i) (eq : (l++w::e).length=s.length)
    (g : Band t r v l' s k) (rel : SameTail l l') (d : On rule t r m)
    (wall : Wall t w) (clear : ¬Wall t (stack (p ⋄ v) l ⋄ w)) :
    Landing t (stack (p ⋄ v) l ⋄ w) e r (i+k) m := by
  induction u with
  | step d' _ ih =>
    have step := Step.left (stack_step (.left d' (r:=v)) l) (r:=w)
    rw [Nat.add_right_comm]
    exact oneLanding step (ih (by omega) (fun bad => clear (.step step bad)))
  | @endBlock c q _ _ _ f y =>
    have step := Step.left (stack_step (fire (a:=c) (b:=q) (t:=v)) l) (r:=w)
    rw [Nat.add_right_comm]
    exact oneLanding step (endBand no free (by omega) f y eq g rel d wall
      (fun bad => clear (.step step bad)))

theorem unaryLoses (h : Path rule p (.k ⋄ y) ∨ Path rule p (.u ⋄ y))
    (u : Pass rule p x e s i) : e.length<s.length := by
  rcases h with k|d
  · exact (excludes ⟨_,k⟩ u).elim
  obtain ⟨_,_,g⟩ := SingleTwinLoop.drop d u
  cases casesPass g with
  | step k => exact (nu k).elim
  | one => simp only [List.length_cons];omega

theorem endPast (h : Path rule p q) (u : Pass rule p x e s i)
    (v : ∀ {j}, j≤i → Pass rule q x e s j → TakesEnd x e s q j) : TakesEnd x e s p i := by
  induction h generalizing i with
  | done => exact v (Nat.le_refl _) u
  | more d _ ih =>
    obtain ⟨_,rfl,g⟩ := needed d u
    exact .step d (ih g (fun l => v (by omega)))

theorem stackedEnd (no : ¬Earn N) (le : i≤N)
    (head : Path rule p (.k ⋄ y) ∨ Path rule p (.u ⋄ y))
    (lower : Path rule y (.k ⋄ v) ∨ Path rule y (.u ⋄ v))
    (u : Pass rule (R p) x e s i) (len : e.length=s.length) (a : On rule x s m) :
    TakesEnd x e s (R p) i := by
  rcases head with h|h
  · have d := SingleArity.trans (SingleSuffix.left h (Q p)) (.more .k .done)
    obtain ⟨_,_,f⟩ := SingleTwinLoop.drop d u
    exact (Nat.ne_of_lt (unaryLoses lower f) len).elim
  apply endPast (SingleSuffix.left h _) u
  intro j b q
  cases casesPass q with
  | step z => exact (stuckU z).elim
  | inner f g =>
    have L := (upper no (by omega) f (.right g a)).1
    rw [List.length_cons] at L
    have := unaryLoses lower g
    exact False.elim (by omega)
  | endBlock f g => exact .endBlock f g

end FrontierResearch.SingleLinked1215

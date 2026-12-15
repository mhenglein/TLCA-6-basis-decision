import FrontierResearch.SingleLinked1215Fence

/-! A gain-one pass into t on the square's spine must expose one of
two unary heads, if the extra argument cannot close the loop. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleArity renaming trans → chase

def Clear (t p : Raw) := ∀ {q}, Step rule (p ⋄ t) q → ¬ Fence t q 0

theorem clearNext (h : Clear t p) (d : Step rule p q) : Clear t q :=
  fun s v => h (.left d) (.pre s v)

theorem hasty (c : ahead p t) (st : Step rule p q) : ahead q t := by
  intro l k a
  obtain ⟨_,_,le,w⟩ := c a
  obtain ⟨_,rfl,h⟩ := take (.left st) w
  exact ⟨_,_,by omega,h⟩

theorem noLate (c : ahead p t) (z : Live rule (R t)) (u : Later rule (p ⋄ t) (R t)) :
    False := by
  apply no_loop _ z
  intro e i v
  obtain ⟨_,_,le,f⟩ := c v
  obtain ⟨_,_,lt,g⟩ := u f
  exact ⟨_,_,Nat.lt_of_lt_of_le lt le,g⟩

theorem maxDead (no : ¬Earn N) (free : ¬Encounter N)
    (n₀ : n≤N) (v : Pass rule p t e r n) (a : On rule t r m)
    (h : e.length=r.length+1) (c : ahead p t) (z : Live rule (R t)) :
    ¬Live rule p :=
  fun l => level no free v n₀ l h a (fun u => noLate c z u.1)

/-- A folded result ending at the input of another peak can contain
no lift. If present its final such lift is an earlier encounter. -/

theorem unfoldPeak (free : ¬Encounter N) (cost : i+j<N)
    (u : Fold y p e s i) (g : Peak x y s r j) (a : On rule x r m) :
    Path rule p y ∧ e=s ∧ Peak x p e r (i+j) := by
  induction u generalizing j with
  | here => rw [Nat.zero_add];exact ⟨.done,rfl,g⟩
  | step d _ ih =>
    obtain ⟨v,h,w⟩ := ih (by omega) g
    rw [Nat.add_right_comm]
    exact ⟨.more d v,h,.step d w⟩
  | lift _ w _ =>
    exact (free ⟨_,_,_,_,_,_,_,_,by omega,w,g,a⟩).elim
  | join _ _ left right =>
    obtain ⟨v,h,w⟩ := right (by omega) g
    obtain ⟨l,k,f⟩ := left (by omega) w
    rw [Nat.add_assoc]
    exact ⟨chase l v,k.trans h,f⟩

def Unary (p t : Raw) :=
  Path rule (p ⋄ t) (.k ⋄ t) ∨ Path rule (p ⋄ t) (.u ⋄ t)

theorem unary (no : ¬Earn N) (free : ¬Encounter N)
    (le : n≤N) (v : Pass rule p t e r n) (a : On rule t r m)
    (hi : e.length=r.length+1) (c : ahead p t)
    (z : Live rule (R t)) (h : Clear t p) : Unary p t := by
  induction n using Nat.strongRecOn generalizing p e with
  | ind n ih =>
    cases casesPass v with
    | step d u =>
      exact (ih _ (by omega) (by omega) u hi (hasty c d)
        (clearNext h d)).imp (.more (.left d)) (.more (.left d))
    | k => exact .inl .done
    | u => exact .inr .done
    | one => apply False.elim; simp only [List.length_cons] at hi; omega
    | inner f g =>
      have b := upper no (by omega) f (.right g a)
      have l := b.1
      rw [List.length_cons] at l
      have g' := (upper no (by omega) g a).1
      have pb := (peaks no free).1 (by omega) f (.right g a) (by rw [List.length_cons];omega)
      have pa := (peaks no free).1 (by omega) g a (by omega)
      have y : After rule _ _ := (b.2 (by rw [List.length_cons];omega)).1
      rcases press no free (by omega) pb (.right g a) (t:=t) (.core (.feed .root)) with w|u
      · exact (h fire (.base w)).elim
      obtain ⟨d,_,_⟩ := unfoldPeak free (by omega) u pa a
      have un := noInnerWall no (by omega) h f (.right g a) (by omega)
      have ans := ih _ (by omega) (by omega) g (by omega)
        (weaken (below c y)) (fun d w => un (.pre d w))
      exact ans.imp (fun l => .more fire (chase d l)) (fun l => .more fire (chase d l))
    | endBlock f w =>
      have l := walkUpper no (by omega) w a
      have b := (upper no (by omega) f (along w a)).2 (by omega)
      exact (noLate c z (before fire b.1)).elim

end FrontierResearch.SingleLinked1215

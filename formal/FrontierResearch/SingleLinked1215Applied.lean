import FrontierResearch.SingleLinked1215Constant

/-! Follow a maximum one operand beyond ordinary peak composition. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- A peak after applying the first operand of this very list. -/
def Applied (p : Raw) (s : List Raw) (k : Nat) :=
  ∃ w e, s=w::e ∧ Tier (p ⋄ w) e k

theorem tierPre (d : Step rule p q) (u : Tier q e n) : Tier p e (n+1) := by
  obtain ⟨_,_,_,_,le,g,h⟩ := u
  exact ⟨_,_,_,_,by omega,.step d g,h⟩

theorem tierBound (u : Tier p e n) (le : n≤k) : Tier p e k := by
  obtain ⟨_,_,_,_,lt,g,h⟩ := u
  exact ⟨_,_,_,_,by omega,g,h⟩

theorem appliedBound (u : Applied p e i) (le : i≤k) : Applied p e k := by
  obtain ⟨_,_,rfl,t⟩ := u
  exact ⟨_,_,rfl,tierBound t le⟩

/-- The peak from y prevents an intervening lift. The test transported
backwards need not be the very same peak and can end at any term. -/
theorem appliedJoin (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j≤N) (lt : i+k≤N) (u : Peak y p (z::e) s i)
    (v : Peak x y s r j) (a : On rule x r m) (h : Applied y s k) :
    Applied (p ⋄ z) e (i+k) := by
  induction i using Nat.strongRecOn generalizing p y z e s j k with
  | ind i ih =>
    cases u with
    | step d f =>
      obtain ⟨_,_,rfl,b⟩ := ih _ (by omega) (by omega) (by omega) f v h
      rw [Nat.add_right_comm]
      exact ⟨_,_,rfl,tierPre (.left (.left d)) b⟩
    | k =>
      obtain ⟨_,_,rfl,b⟩ := h
      rw [Nat.add_comm]
      exact ⟨_,_,rfl,tierPre (.left .k) b⟩
    | u f l =>
      obtain ⟨_,_,eq,_,_,_,_,b,g,a'⟩ := h
      cases eq
      have top := (peaks no free).1 (by omega) f (summit g a')
        (by rw [List.length_cons,l])
      have join := (peaks no free).2 (by omega) top g a'
      exact ⟨_,_,rfl,_,_,_,_,by omega,.step fire join,a'⟩
    | @pair _ d b _ _ mid _ f h' g len c =>
      have z' := (peaks no free).2 (by omega) c v a
      have b' := (peaks no free).1 (by omega) g (summit z' a)
        (by rw [List.length_cons,len])
      have low := ih _ (by omega) (by omega) (by omega) c v h
      obtain ⟨_,_,rfl,t⟩ := ih _ (by omega) (by omega) (by omega) b' z' low
      exact ⟨_,_,rfl,tierBound (tierPre (.left fire) t) (by omega)⟩
    | lift g f =>
      have := peakCost g
      exact (free ⟨_,_,_,_,_,_,_,_,by omega,f,v,a⟩).elim

theorem sourceExcludes (free : ¬Encounter N) (lt : i+j<N)
    (u : Source p e i) (v : Tier p e j) : False := by
  obtain ⟨_,_,_,_,_,price,w,f⟩ := u
  obtain ⟨_,_,_,_,le,g,a⟩ := v
  obtain ⟨_,_,peak⟩ := unfoldPeak free (by omega) f g a
  exact free ⟨_,_,_,_,_,_,_,_,by omega,w,peak,a⟩


open SingleRightFilter (Guard)

/-- The input of the two neutral passes is existential. The final
list is fixed. No peak can begin at the triple on this input. -/
def BothZero (x : Raw) (r : List Raw) (n : Nat) :=
  ∃ e s i j, i+j<n ∧ Pass rule x (Q x) e s i ∧ e.length=s.length ∧
    Pass rule x x s r j ∧ s.length=r.length ∧ ¬Tier (R x) e (i+j)

theorem bothSmaller (u : BothZero x r n) (h : n≤k) : BothZero x r k := by
  obtain ⟨_,_,_,_,lt,g⟩ := u
  exact ⟨_,_,_,_,by omega,g⟩

/-- In the alternative from a maximal pass, a maximal entry to
the square already gives a peak with one more operand applied. -/
theorem zerosUnder (no : ¬Earn N) (free : ¬Encounter N) (le : i≤N)
    (pays : Pays p)
    (v : Pass rule p x e r i) (hi : e.length=r.length+1) (a : On rule x r m) :
    ¬Applied (p ⋄ x) e i → BothZero x r i := by
  intro stop
  induction i using Nat.strongRecOn generalizing p e with
  | ind i ih =>
    cases casesPass v with
    | @step _ q _ _ _ _ d f =>
      have h := paysStep pays d
      refine bothSmaller (ih _ (by omega) (by omega) h f hi ?_) (by omega)
      rintro ⟨_,_,rfl,b⟩
      exact stop ⟨_,_,rfl,tierPre (.left (.left d)) b⟩
    | k => exact (paysK pays).elim
    | u => exact (paysU pays).elim
    | one => apply False.elim; simp only [List.length_cons] at hi;omega
    | @inner c b _ _ mid _ _ _ f g =>
      have h := (upper no (by omega) f (.right g a)).1
      have k := (upper no (by omega) g a).1
      rw [List.length_cons] at h
      have bot := (peaks no free).1 (by omega) g a (by omega)
      have top := (peaks no free).1 (by omega) f (.right g a) (by rw [List.length_cons];omega)
      have h' := paysFirst no free (by omega) pays f (by rw [List.length_cons];omega) bot a
      refine bothSmaller (ih _ (by omega) (by omega) h' g (by omega) ?_) (by omega)
      intro u
      obtain ⟨_,_,rfl,p⟩ := appliedJoin no free (by omega) (by omega) top bot a u
      exact stop ⟨_,_,rfl,tierPre (.left fire) p⟩
    | endBlock f w =>
      have h := (upper no (by omega) f (along w a)).1
      have k := walkUpper no (by omega) w a
      rcases gateCases no (by omega) ⟨_,_,w,by omega⟩ a with
        ⟨_,_,_,rfl,p,len,exit⟩|⟨_,_,_,rfl,p,l,u,z⟩|⟨_,_,_,rfl,_,_,u,z⟩
      · have act := exitActive exit a
        have bot := (peaks no free).1 (by omega) p act len
        have top := (peaks no free).1 (by omega) f (along w a) (by omega)
        cases e with
        | nil => apply False.elim;rw [List.length_nil] at hi;omega
        | cons =>
          have join := (peaks no free).2 (by omega) top bot act
          exact (stop ⟨_,_,rfl,_,_,_,_,by omega,.step (.left fire) join,act⟩).elim
      · have := stepsCost f
        refine ⟨_,_,_,_,by omega,p,l,u,z,?_⟩
        rintro ⟨_,_,_,_,b,g,act⟩
        have top := (peaks no free).1 (by omega) f (along w a) (by omega)
        cases e with
        | nil => rw [List.length_nil] at hi;omega
        | cons =>
          have join := (peaks no free).2 (by omega) top g act
          exact stop ⟨_,_,rfl,_,_,_,_,by omega,.step (.left fire) join,act⟩
      exact (noSame no free (by omega) u a z).elim

end FrontierResearch.SingleLinked1215

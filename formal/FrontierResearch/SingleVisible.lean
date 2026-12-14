import FrontierResearch.SingleExtract
import FrontierResearch.SingleLive

/-! Equality in the two-name interpretation is enough for the action
tests below. No equality of operators is inferred by cancelling input. -/
namespace FrontierResearch.SingleVisible
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)
open LastBlock (basis)

abbrev Eqn (c : Row) (p q : Raw) := Conv (interp c p) (interp c q)

theorem eqn (s : Path c p q) : Eqn c p q := by
  induction s with
  | done => exact .refl _
  | more m _ ih => exact (SingleLive.equation m).trans ih

theorem right (p : Raw) (e : Eqn c a b) : Eqn c (p ⋄ a) (p ⋄ b) := .ap (.refl _) e
theorem left (e : Eqn c a b) (p : Raw) : Eqn c (a ⋄ p) (b ⋄ p) := .ap e (.refl _)

theorem lift (e : Eqn c a b) (l : List Raw) : Eqn c (stack a l) (stack b l) := by
  induction l generalizing a b with
  | nil => exact e
  | cons _ _ ih => exact ih (left e _)

theorem switch (e : Eqn c a b) (s : Path c (stack a l) X) : Path c (stack b l) X :=
  bare ((lift e l).symm.trans (eqn s))

theorem drop (s : Step c p q) (h : End c (stack p l) n) :
    ∃ i, n = i+1 ∧ End c (stack q l) i := remove (stack_step s _) h

theorem none_old (s : Path c (stack p l) X) (h : old p) (v : Every old l) : False := by
  have a : old (stack p l) := by
    clear s
    induction l generalizing p with
    | nil => exact h
    | cons _ _ ih => exact ih ⟨h,(pop v).1⟩ (pop v).2
  exact preserve step_old s a rfl

theorem stuck_eq (s : Path c p q) (t : startsX p) : p = q := by
  cases s with
  | done => rfl
  | more v _ => exact (stuck v t).elim

theorem applied (s : Path c (stack (X ⋄ q) l) X) : False :=
  nonempty X q l (stuck_eq s (remains l (p := X ⋄ q) rfl))

theorem over (e : Eqn c (X ⋄ p ⋄ q) (X ⋄ z)) : False := by
  obtain ⟨w,s,_⟩ := unary (p := X ⋄ p ⋄ q) (c := c) (i := none) e
  cases stuck_eq s (by rfl)

theorem opposite (e : Eqn c (F ⋄ p ⋄ q) (X ⋄ z)) : False := by
  obtain ⟨w,s,_⟩ := unary (p := F ⋄ p ⋄ q) (c := c) (i := none) e
  have t := preserve (P := SingleHead.Hit c) (fun m => (SingleHead.hit_step m).mp) s
    ⟨_,.done,rfl⟩
  exact SingleHead.no_hit (p := X ⋄ w) rfl t

theorem plain (h : SingleStore.closed p) : old p := by
  induction p with
  | name => contradiction
  | k | u => trivial
  | ap _ _ f g => exact ⟨f h.1,g h.2⟩

theorem short (a : Partial p) (s : End c p n) : False := by
  obtain ⟨_,v⟩ := partial_lam a c
  have t := Head.expose_name (v.symm.trans (eqn (path s)))
  cases t with
  | more m _ => cases m

theorem inert (a : Neutral i p j) (s : End c (stack (p ⋄ X) l) n) : False := by
  have no {j : Nat} (z : Raw) (h : Neutral i z j) (v : Raw) :
      ∃ k, Neutral i (stack (z ⋄ v) l) k := by
    clear a s
    induction l generalizing z j v with
    | nil => exact ⟨_,.arg h⟩
    | cons _ _ ih => exact ih _ (.arg h) _
  obtain ⟨_,b⟩ := no p a X
  have e {t} {k : Nat} (m : End c t n) (a : Neutral i t k) : t = X := by
    cases m with
    | done => rfl
    | more f _ => exact (SingleProbe.neutral_stuck a f).elim
  exact nonempty p X l (e s b)

theorem need (h : Complete (basis c)) :
    ∃ p, old p ∧ ∀ y z, Path c (p ⋄ X ⋄ y ⋄ z) X := by
  obtain ⟨t,g,e⟩ := h (SingleDepth.target 2)
  obtain ⟨p,hp,r⟩ := SingleStore.pure_tree g
  have a := Cancel.conv_substitute e (n := 2) Empty.elim
  rw [← r] at a
  have w := Conv.beta (SingleSeries.pad 2 (T.var (n := 1) none)) (interp c X) Empty.elim
  rw [SingleDepth.subst] at w
  have b : Eqn c (p ⋄ X) (.k ⋄ (.k ⋄ X)) := (Conv.ap a (.refl _)).trans w
  refine ⟨p,plain hp,fun y z => bare ?_⟩
  have v : Eqn c (.k ⋄ (.k ⋄ X) ⋄ y) (.k ⋄ X) := k_two _ _
  exact (left (left b y) z).trans ((left v z).trans (k_two _ _))

end FrontierResearch.SingleVisible

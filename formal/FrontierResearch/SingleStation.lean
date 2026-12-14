import FrontierResearch.SingleYield

/-! Abstract rule interface for U a b z → b L₁ … Lₘ R(a,z) a T₁ … Tₖ. Only the first trailing argument needs to be a. -/
namespace FrontierResearch.SingleStation
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleYield

structure Network where
  c : Row
  before : Raw → List Raw
  after : Raw → List Raw
  middle : Raw → Raw → Raw
  k : Nat
  length : ∀ a, (after a).length = k
  leading : ∀ {a}, old a → Every old (before a)
  trailing : ∀ {a}, old a → Every old (after a)
  marked : ∀ {a}, old a → Store (a ⋄ X) (middle a X)
  rooted : ∀ a, Every (fun t => ∃ l, t = stack a l) (before a)
  root : ∀ a z, ∃ l, 1 ≤ List.length l ∧ middle a z = stack a l
  move : ∀ a b z, Step c (.u ⋄ a ⋄ b ⋄ z)
    (stack (stack b (before a) ⋄ middle a z ⋄ a) (after a))

def supply (s : Network) (a z : Raw) :=
  s.before a ++ s.middle a z :: a :: s.after a

def Bound (s : Network) := ∀ a, Kind s.c a →
  ∀ z l, s.k+2 ≤ List.length l → Arrive s.c (stack (s.middle a z) l) z 1

theorem length (s : Network) (a z : Raw) :
    (supply s a z).length = (s.before a).length + (s.k+2) := by
  rw [supply,List.length_append,List.length_cons,List.length_cons,s.length]

theorem action (s : Network) (a b z : Raw) : Step s.c (.u ⋄ a ⋄ b ⋄ z) (stack b (supply s a z)) := by
  rw [supply,stack_append]
  exact s.move _ _ _

theorem run (s : Network) (a b z : Raw) (t : List Raw) :
    Path s.c (stack (.u ⋄ a ⋄ b ⋄ z) t) (stack b (supply s a z ++ t)) := by
  rw [stack_append]
  exact .more (stack_step (action s _ _ _) _) .done

theorem first (s : Network) (a z : Raw) : ∃ l t : List Raw,
    supply s a z = stack a l :: t ∧ s.k+1 ≤ t.length ∧ s.k+2 ≤ t.length+l.length := by
  have r := s.rooted a
  have h := s.length a
  unfold supply
  generalize s.before a = bs at r ⊢
  cases bs with
  | nil =>
    obtain ⟨l,b,e⟩ := s.root a z
    rw [e,List.nil_append]
    exact ⟨l,_,rfl,by rw [List.length_cons];omega,by rw [List.length_cons];omega⟩
  | cons x l =>
    obtain ⟨v,e⟩ := (pop r).1
    rw [List.cons_append,e]
    exact ⟨v,_,rfl,by rw [List.length_append,List.length_cons,List.length_cons];omega,
      by rw [List.length_append,List.length_cons,List.length_cons];omega⟩

theorem second (s : Network) (a z : Raw) : ∃ x l t,
    supply s a z = x :: stack a l :: t := by
  have r := s.rooted a
  unfold supply
  generalize s.before a = bs at r ⊢
  cases bs with
  | nil => exact ⟨_,[],_,rfl⟩
  | cons x l =>
    cases l with
    | nil =>
      obtain ⟨u,_,h⟩ := s.root a z
      rw [h]
      exact ⟨_,_,_,rfl⟩
    | cons y t =>
      obtain ⟨w,h⟩ := (pop (pop r).2).1
      rw [h]
      exact ⟨_,_,_,rfl⟩

theorem goodOne (s : Network) (a : Raw) : Good s.c (.u ⋄ a) := by
  intro z y w
  exact early (run s a z y [w]) (now _ _ (by rw [List.length_append,length]; omega))

theorem relay (s : Network) (a z b : Raw) (t : List Raw) (h : s.k+1 ≤ t.length)
    (v : Kind s.c a) :
    Arrive s.c (stack a (supply s b z ++ t)) b (s.k+2) := by
  rcases v with q | q
  · obtain ⟨w,l,e,g,d⟩ := first s b z
    rw [e,List.cons_append,stack]
    have m := applyGood q (stack b w) (l ++ t) (by rw [List.length_append]; omega)
    exact lower (SingleYield.more m) (by rw [List.length_append]; omega)
  · obtain ⟨x,l,r,e⟩ := second s b z
    obtain ⟨y,d,w⟩ : ∃ y d, r ++ t = y :: d := by
      cases r with
      | cons => exact ⟨_,_,rfl⟩
      | nil =>
        cases t with
        | nil => simp at h
        | cons => exact ⟨_,_,rfl⟩
    refine early (lift q _) ?_
    rw [e,List.cons_append,List.cons_append,w]
    exact early (run s x (stack b l) y d) (lower (SingleYield.more
      (now (stack b l) (supply s x y ++ d) (n := s.k+2) (by rw [List.length_append,length];omega)))
      (Nat.le_add_left _ _))

theorem applyMiddle (s : Network) (e : Bound s) (v : Kind s.c a)
    (h : Arrive s.c p (s.middle a z) (s.k+2)) : Arrive s.c p z 1 := by
  obtain ⟨l,r,m⟩ := h
  exact early m (e _ v _ l r)

theorem transfer (s : Network) (e : Bound s) (a b : Raw)
    (v : Kind s.c a) (u : Kind s.c (stack b (s.before a))) : Good s.c (.u ⋄ a ⋄ b) := by
  intro z y w
  refine early (.more (stack_step (s.move a b z) [y,w]) .done) ?_
  refine applyMiddle s e v ?_
  rw [← stack_append]
  have i := s.length a
  rcases u with g | g
  · exact lower (applyGood g (s.middle a z) (a :: (s.after a ++ [y,w]))
      (by rw [List.length_cons,List.length_append];simp)) (by simp [i])
  · let l := s.after a ++ [y,w]
    have h : l.length = s.k+2 := by simp [l,i]
    obtain ⟨r,t,m⟩ : ∃ r t, l = r :: t := by
      cases q : l with
      | nil => rw [q,List.length_nil] at h; exfalso; omega
      | cons => exact ⟨_,_,rfl⟩
    rw [m,List.length_cons] at h
    refine early (lift (ap (ap g _) _) l) ?_
    rw [m,stack]
    exact early (run s _ _ _ t) (relay s a _ _ t (by omega) v)

end FrontierResearch.SingleStation

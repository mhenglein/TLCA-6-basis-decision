import FrontierResearch.SingleBalance

/-! If the first two operands are copies of a, a D after any run of L's consumes the U test. This is independent of the remaining slots. -/
namespace FrontierResearch.SingleLastD
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleWord SingleYield SingleStation SingleBalance
open SingleShape (Block dot)
open LastBlock (basis)

def Twin (s : Network) := ∀ a, ∃ t, s.before a = a :: a :: t

def Twice (c : Row) (p z : Raw) :=
  ∀ t, Arrive c (stack (p ⋄ p ⋄ p) t) z 1

theorem firstTwo (s : Network) (e : Twin s) (a z : Raw) :
    ∃ y l, supply s a z = a :: a :: y :: l := by
  obtain ⟨l,h⟩ := e a
  rw [supply,h,List.cons_append,List.cons_append]
  cases l with
  | nil => exact ⟨_,_,rfl⟩
  | cons => exact ⟨_,_,rfl⟩

theorem double (s : Network) (e : Twin s) (v : Twice s.c p z)
    (q : Path s.c a .u) (x : Raw) (t : List Raw) :
    Arrive s.c (stack a (supply s p x ++ t)) z 1 := by
  refine early (lift q _) ?_
  obtain ⟨y,l,h⟩ := firstTwo s e p x
  rw [h,List.cons_append,List.cons_append,List.cons_append]
  refine early (SingleStation.run s p p y (l ++ t)) ?_
  obtain ⟨w,g⟩ := e p
  rw [supply,g,List.cons_append,List.cons_append,List.cons_append,List.cons_append]
  exact v _

theorem descend (s : Network) (e : Twin s) (q : Path s.c a .u) (v : Twice s.c p z) :
    Twice s.c (a ⋄ p) z ∧ Hot s.c (a ⋄ p ⋄ a) z := by
  constructor
  · intro t
    refine early (lift (ap (ap (ap q p) (a ⋄ p)) (a ⋄ p)) t) ?_
    refine early (SingleStation.run s p (a ⋄ p) (a ⋄ p) t) ?_
    obtain ⟨x,l,h⟩ := firstTwo s e p (a ⋄ p)
    rw [h,List.cons_append,List.cons_append,List.cons_append]
    refine early (lift (ap (ap (ap q p) p) p) (x :: (l ++ t))) ?_
    refine early (SingleStation.run s p p p _) ?_
    obtain ⟨w,g⟩ := e p
    rw [supply,g,List.cons_append,List.cons_append,List.cons_append,List.cons_append]
    exact v _
  · intro l h
    cases l with
    | nil => contradiction
    | cons x t =>
      exact early (lift (ap (ap (ap q p) a) x) t)
        (early (SingleStation.run s p a x t) (double s e v q x t))

theorem further (h : Hot c p z) (a : Raw) : Twice c p z ∧ Hot c (p ⋄ a) z :=
  ⟨fun t => h (p :: p :: t) (by simp), fun l e => h (a :: l) (by rw [List.length_cons];omega)⟩

theorem both (s : Network) (e : Twin s) (q : Path s.c a .u) (z : Raw) (w : Word) :
    Twice s.c (form a z w) z ∧ Hot s.c (form a z w ⋄ a) z := by
  induction w with
  | start => exact descend s e q (p := z) (fun l => now z (z :: z :: l) (by simp))
  | L _ ih => exact descend s e q ih.1
  | D _ ih => exact further ih.2 a

theorem blocked (ps ts : List Block) {w : Word} (h : score (.D w) = some d)
    (b : d ≤ ts.length+1) : ¬ Complete (basis (rule (dot :: dot :: ps) (.D w) ts)) := by
  apply exclude _ _ (sound h) b
  intro a q z
  let s := net (dot :: dot :: ps) (.D w) ts
  have e : Twin s := fun p => ⟨fill p ps,rfl⟩
  exact (both s e q z w).2

theorem lld (ps ts : List Block) :
    ¬ Complete (basis (rule (dot :: dot :: ps) (.D (.L .start)) ts)) :=
  blocked ps ts (d := 1) rfl (Nat.le_add_left _ _)

end FrontierResearch.SingleLastD

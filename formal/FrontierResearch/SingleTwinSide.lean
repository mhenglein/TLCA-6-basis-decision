import FrontierResearch.SingleTwinJoin

/-! Bare primitives and the second slot. -/
namespace FrontierResearch.SingleTwinSide
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (last basis feed)
open SingleShape (Block dot)
open SingleShadowSquare (square node)
open SingleShadowRho (rho)
open SingleYield (ap lift)
open SingleTwinSim
variable {c d : Row} {a b t z p q x y W f p' q' a' b' t' z' : Raw}
variable {e r s l : List Raw} {i j k n m h N : Nat}
variable {P Q : List Block} {w : Block}

open SingleTwinForm SingleTwinEnd SingleTwinJoin

theorem oldFirst (h : Upper P N) (k : n<N)
    (u : Pass (rule P) (B P b z) (t ⋄ z) (z::e) r n)
    (act : On (rule P) t (z::r) m) :
    Bound P .u t (b::z::e) (z::r) (n+1) := by
  have v := (h k u (.left act)).1
  simp only [List.length_cons] at v
  unfold Bound
  simp only [List.length_cons]
  refine ⟨by omega,fun eq W x y s d => ?_⟩
  cases s with
  | held g => exact escaped (first u) g
  | u => exact ⟨.u d u (by omega),.inr (.inr (.inl ⟨.done,.done⟩))⟩

theorem earlier (h : Upper P N) (k : n<N)
    (v : Walk (rule P) t b z (rule P) SingleFollow.fst e r n)
    (act : On (rule P) t r m) : Bound P .u t (b::z::e) r (n+1) := by
  unfold rule at v
  cases v with
  | right _ s => cases s
  | left s =>
    cases s with
    | left p =>
      obtain ⟨l,_,w⟩ := oldSide (P:=P) p (by decide)
      cases w
    | right p u =>
      cases u with
      | right _ w => cases w
      | left w =>
        cases w
        rw [fix] at p
        exact oldFirst h k p act

theorem secondLoss (v : Walk c a t z (rule P) SingleFollow.snd e r n) :
    e.length + P.length + 2 ≤ r.length := by
  unfold rule at v
  cases v with
  | right _ u => cases u
  | left s =>
    cases s with
    | left p =>
      obtain ⟨l,h,w⟩ := oldSide (P:=P) (d:=gr) p (by decide)
      cases w
      simp only [List.length_append,List.length_cons]
      omega
    | right _ u =>
      cases u with
      | left w | right _ w => cases w

theorem kCase (P : List Block) : Bound P .k t (z::e) e 1 := by
  refine ⟨Nat.le_refl _,fun _ W p' t' v w => ?_⟩
  cases v with
  | held g => exact escaped .k g
  | k => exact ⟨.k,.inr (.inl ⟨.done,.done⟩)⟩

theorem stepCase (h : Upper P N) (s : Step (rule P) p q)
    (u : Pass (rule P) q t e r n) (v : On (rule P) t r m) (k : n<N) :
    Bound P p t e r (n+1) := by
  obtain ⟨g,f⟩ := h k u v
  refine ⟨g,fun eq W p' t' i j => ?_⟩
  rcases matchStep s i with z|⟨_,s',x⟩
  · exact escaped (.step s u) z
  exact move (.left s) (.left s') (f eq x j)

end FrontierResearch.SingleTwinSide

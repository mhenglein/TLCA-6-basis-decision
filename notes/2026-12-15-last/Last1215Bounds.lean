import FrontierResearch.SingleTimeBase

/-! A gain of one exposes K. The equality cases at gain zero also
matter because the same argument is used twice in the final operand. -/
namespace FrontierResearch.Last1215
open SingleTrace SingleFollow SingleFollowHead SingleTimeBase
open SingleArity (trans)
open SingleYield (ap)
open TriadRows (Row kr gr hole)

variable {c d f : Row} {a b z p q t x : Raw} {e r s : List Raw} {N n m : Nat}

def Neutral (c : Row) (p t : Raw) : Prop :=
  Path c p .u ∨ (¬Live c p ∧ Path c (p ⋄ t) t) ∨ Path c (p ⋄ t) (.k ⋄ (t ⋄ t))

def Bound (c : Row) (p t : Raw) (e r : List Raw) : Prop :=
  e.length ≤ r.length+1 ∧ (e.length = r.length+1 → Path c p .k) ∧
    (e.length = r.length → Neutral c p t)

def IH (c : Row) (N : Nat) : Prop :=
  ∀ {p t e r n m}, Pass c p t e r n → On c t r m → n < N → Bound c p t e r

theorem dead (h : Path c p q) (d : ¬Live c q) : ¬Live c p := by
  induction h with
  | done => exact d
  | more v _ ih => exact no_move v (ih d)

theorem earlier (v : Step c p q) (h : Bound c q t e r) : Bound c p t e r := by
  refine ⟨h.1, fun eq => .more v (h.2.1 eq),fun eq => ?_⟩
  rcases h.2.2 eq with a|⟨d,a⟩|a
  · exact .inl (.more v a)
  · exact .inr (.inl ⟨no_move v d,.more (.left v) a⟩)
  exact .inr (.inr (.more (.left v) a))

theorem impossible (v : Path c p (.k ⋄ p)) : ¬Live c p := by
  have late {q : Raw} (w : Path c q (.k ⋄ p)) : After c q p := by
    generalize he : Raw.k ⋄ p = target at w
    induction w with
    | done => subst_vars; exact both (any noK) SingleTimeBase.refl
    | more s _ ih => exact weaken (before s (ih he))
  generalize he : Raw.k ⋄ p = target at v
  cases v with
  | done => have ne : sizeOf (Raw.k ⋄ p) ≠ sizeOf p := by simp
            exact False.elim (ne (congrArg sizeOf he))
  | more s t => subst target; exact no_loop (before s (late t))

theorem selfLoss (ih : IH c N) (v : Pass c t t e r n)
    (h : On c t r m) (l : n < N) : e.length < r.length := by
  obtain ⟨s,b,a⟩ := ih v h l
  have w : Live c t := ⟨_,_,h⟩
  by_cases z : e.length = r.length + 1
  · exact (dead (b z) noK w).elim
  by_cases y : e.length = r.length
  · rcases a y with u|u|u
    · exact (dead u noU w).elim
    · exact (u.1 w).elim
    exact (impossible u ⟨_,_,.right v h⟩).elim
  omega

/-- Budget for every activated path from a block to its selected leaf. -/
def Score (c : Row) (N : Nat) (a b z : Raw) (d : Row) (i : Int) : Prop :=
  ∀ {e r n m}, Walk c a b z d thd e r n → On c z r m → n < N →
    (e.length : Int) ≤ r.length + i

variable {i j k : Int}

theorem Score.raise (s : Score c N a b z d i) (l : i ≤ j) : Score c N a b z d j := by
  intro e r n m w h t
  have := s w h t
  omega

theorem combine (u : Score c N a b z d i) (v : Score c N a b z f j)
    (cost : ∀ {e r n m}, Pass c (run a b z d) (run a b z f) e r n →
      On c (run a b z f) r m → n < N → (e.length : Int) ≤ r.length + k) :
    Score c N a b z (.fork d f) (max (i-1) (j+k)) := by
  intro e r n m w h l
  cases w with
  | left w =>
    have t := u w h l
    rw [List.length_cons] at t
    omega
  | right p w =>
    have t := v w h (by omega)
    have s := cost p (along w h) (by omega)
    omega

theorem fork (ih : IH c N) (u : Score c N a b z d i) (v : Score c N a b z f j) :
    Score c N a b z (.fork d f) (max (i-1) (j+1)) :=
  combine u v (by
    intro e r n m p h l
    have := (ih p h l).1
    omega)

theorem held (ih : IH c N) (y : ¬Path c (run a b z d) .k)
    (u : Score c N a b z d i) (v : Score c N a b z f j) :
    Score c N a b z (.fork d f) (max (i-1) (j+0)) :=
  combine u v (by
    intro e r n m p h l
    obtain ⟨s,t,_⟩ := ih p h l
    have := mt t y
    omega)

theorem varScore : Score c N a b z hole 0 := by
  intro e r n m w h l
  cases w
  omega

theorem square (ih : IH c N) : Score c N a b z (.fork hole hole) (-1) := by
  refine combine (k := -1) varScore varScore ?_
  intro e r n m p h l
  have := selfLoss ih p h l
  omega

def depth : Row → Nat
  | .leaf _ => 0
  | .fork l r => max (depth l) (depth r) + 1

theorem byDepth (ih : IH c N) (d : Row) : Score c N a b z d (depth d) := by
  induction d with
  | leaf i =>
    intro e r n m w h l
    cases w
    simp [depth]
  | fork d f u v =>
    exact Score.raise (fork ih u v) (by rw [depth];omega)

end FrontierResearch.Last1215

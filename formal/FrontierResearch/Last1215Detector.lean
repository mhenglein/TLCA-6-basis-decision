import FrontierResearch.Last1215Tree
import FrontierResearch.Last1215Bounds

/-! If the two applications of the detector pay fully, we can test
the very input selected on the central path. The six K wrappers there
are fresh at each link. No condition on earlier links is needed. -/
namespace FrontierResearch.Last1215
open SingleTrace SingleFollow SingleFollowHead SingleTimeBase
open SingleArity (trans)
open SingleYield (ap)
open TriadRows (Row kr gr hole)

variable {c d f : Row} {a b z p q t x : Raw} {e r s : List Raw} {N n m : Nat}

variable {g v y w : Raw} {i : Int}

theorem notBare (h : Path c p (.k ⋄ q)) (j : Path c p .k) : False := by
  generalize hx : Raw.k ⋄ q = x at h
  induction h with
  | done =>
    subst_vars
    cases j with | more s => exact stuckK s
  | more s _ ih =>
    cases j with
    | done => cases s
    | more t u => cases SingleSuffix.unique s t; exact ih u hx

theorem peel (s : Path c p .k) (t x : Raw) :
    Path c (p ⋄ t ⋄ x) t :=
  SingleArity.trans (ap (ap s t) x) (.more .k .done)

/-- The probe g v τ₃ k must return bare K. Neither a K action
nor an identity nor the K (v v) case can pass this test. -/
theorem detector (s : Path c p .k) (eq : v = pad Raw.ap p 6 t)
    (h : Path c (g ⋄ v ⋄ y ⋄ w) .k) (no : ¬Path c g .u)
    (m : Bound c g v e r) : e.length < r.length := by
  subst v
  let f := pad Raw.ap p
  obtain ⟨le,pos,zero⟩ := m
  by_cases b : e.length=r.length+1
  · have z := ap (peel (pos b) (f 6 t) y) w
    exact (notBare (trans z (SingleArity.trans (peel s (f 5 t) w) (ap s _))) h).elim
  by_cases b : e.length=r.length
  · rcases zero b with q|⟨_,q⟩|q
    · exact (no q).elim
    · have z := ap (ap q y) w
      have path := trans z (SingleArity.trans (ap (peel s (f 5 t) y) w)
        (SingleArity.trans (peel s (f 4 t) w) (ap s _)))
      exact (notBare path h).elim
    have z := SingleArity.trans (ap q y) (.more .k .done)
    have path := SingleArity.trans (ap z w) (SingleArity.trans (ap (peel s (f 5 t) (f 6 t)) w)
      (SingleArity.trans (peel s (f 4 t) w) (ap s _)))
    exact (notBare path h).elim
  omega

theorem different (a : Path c p .u) (b : Path c p .k) : False := by
  generalize hx : Raw.u = x at a
  induction a with
  | done => subst_vars; cases b with | more s => cases s
  | more s _ ih =>
    cases b with
    | done => cases s
    | more t u => cases SingleSuffix.unique s t; exact ih u hx

theorem padScore (ih : IH c N) (n : Nat) (s : Score c N a b z d i) (l : 0 ≤ i) :
    Score c N a b z (pad Body.fork kRow n d) (i+n) := by
  induction n with
  | zero => simp only [Int.natCast_zero,Int.add_zero];exact s
  | succ n h => exact Score.raise (fork ih (square ih) h) (by omega)

theorem padWeak (ih : IH c N) (n : Nat) (s : Score c N a b z d i) (l : 0 ≤ i)
    (bad : ¬ Path c (run a b z kRow) .k) :
    Score c N a b z (pad Body.fork kRow n d) i := by
  induction n with
  | zero => exact s
  | succ n h => exact Score.raise (held ih bad (square ih) h) (by omega)

theorem gCost (ih : IH c N) : Score c N a b z gRow 6 :=
  Score.raise (byDepth ih gRow) (by decide)

abbrev probe (v : Row) := check Body.fork gRow v (RankMachine.tag Body.fork kRow 3) kRow
abbrev center (v : Row) := check Body.fork gRow v kRow kRow
abbrev link (d : Row) := layer Body.fork kRow gRow d

theorem probeScore (ih : IH c N) (s : Score c N a b z d (i+6)) (l : 0 ≤ i) :
    Score c N a b z (probe d) (i+5) := by
  have t : Score c N a b z (RankMachine.tag Body.fork kRow 3) 4 :=
    Score.raise (byDepth ih _) (by decide)
  have l₁ : Score c N a b z (.fork gRow d) (i+7) := Score.raise (fork ih (gCost ih) s) (by omega)
  have l₂ : Score c N a b z (.fork (.fork gRow d) (RankMachine.tag Body.fork kRow 3)) (i+6) :=
    Score.raise (fork ih l₁ t) (by omega)
  change Score c N a b z (.fork (.fork (.fork gRow d) (RankMachine.tag Body.fork kRow 3)) (.fork hole hole)) (i+5)
  exact Score.raise (j:=i+5) (fork ih l₂ (square ih)) (by omega)

theorem centerScore (ih : IH c N) (s : Score c N a b z d i) (l : 0 ≤ i) :
    Score c N a b z (center d) (max 3 (i-1)) :=
  Score.raise (fork ih (fork ih (fork ih (gCost ih) s) (square ih)) (square ih)) (by omega)

end FrontierResearch.Last1215

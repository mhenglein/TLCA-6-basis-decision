import FrontierResearch.SingleTwinSide

/-! A partial U carrying the selected term forces a head loop one square up. -/
namespace FrontierResearch.SingleTwinLoop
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

open SingleTwinForm SingleTwinEnd SingleTwinSide

def Begins (w : Block) := w ≠ dot

def First (P : List Block) := ∃ w Q, P=w::Q ∧ Begins w

theorem closed (c : Row) (p q : Raw) (p₁ : ∀ {a}, Step c p a → False)
    (p₂ : ∀ {a}, Step c q a → False) (y : Path c t p) (z : Path c t q) : p=q := by
  induction y with
  | done => cases z with
    | done => rfl
    | more s => exact (p₁ s).elim
  | more s _ ih =>
    cases z with
    | done => exact (p₂ s).elim
    | more s' e => cases SingleSuffix.unique s s';exact ih p₁ e

theorem drop (s : Path c p q) (v : Pass c p t e r n) :
    ∃ i, i≤n ∧ Pass c q t e r i := by
  induction s generalizing n with
  | done => exact ⟨_,Nat.le_refl _,v⟩
  | more y _ ih =>
    obtain ⟨_,rfl,z⟩ := needed y v
    obtain ⟨_,k,a⟩ := ih z
    exact ⟨_,Nat.le_succ_of_le k,a⟩

theorem suffix (h : Stop c W z) (l : List Raw) : Stop c W (stack z l) := by
  induction l generalizing z with
  | nil => exact h
  | cons _ _ ih => exact ih (stop h _)

theorem carry (h : Stop c W z) (P : List Block) (a t : Raw) :
    Stop c W (run a z t (front P)) := by
  obtain ⟨l,_,eq⟩ := feedRun gr P a z t
  unfold front
  rw [eq]
  exact suffix h _

theorem recycle (h : Stop (rule P) W z)
    (a : Stop (rule P) W (q ⋄ z) ∨
      ∃ d, Path (rule P) (q ⋄ z) (.u ⋄ d ⋄ z))
    (y : Raw) : Stop (rule P) W (q ⋄ z ⋄ y) := by
  rcases a with v | ⟨d,v⟩
  · exact stop v _
  obtain ⟨l,g⟩ := stop (stop (carry h P .k y) (d ⋄ y)) y
  exact ⟨l,SingleArity.trans (ap v _) (.more fire g)⟩

theorem send (w : Block) (g : Stop c W t) :
    Stop c W (run a b t (last w)) := by
  induction w with
  | leaf => exact g
  | fork _ _ ih _ => exact stop ih _

theorem feedStop (v : Path (rule (w::P)) (q ⋄ q) (.u ⋄ a ⋄ q))
    (f : ∀ {W z}, Sim (rule (w::P)) W q z →
      End (rule (w::P)) W (q ⋄ q) (q ⋄ z) q z)
    (held : Stop (rule (w::P)) W (run .k q t (last w))) :
    Stop (rule (w::P)) W (B (w::P) q t ⋄ (a ⋄ t) ⋄ t) := by
  let z := run .k q t (last w)
  have use : Stop (rule (w::P)) W (q ⋄ z) ∨
      ∃ d, Path (rule (w::P)) (q ⋄ z) (.u ⋄ d ⋄ z) := by
    rcases f (.held held) with a|⟨s,_⟩|⟨s,_⟩|⟨_,d,_,t⟩
    · exact .inl a
    · cases closed _ _ _ stuckU stuckK v s
    · cases closed _ _ _ stuckU nu v s
    exact .inr ⟨_,t⟩
  obtain ⟨l,_,eq⟩ := feedRun (.fork gr (last w)) P .k q t
  unfold B front
  rw [feed,eq]
  change Stop _ W (stack (q ⋄ z) l ⋄ _ ⋄ _)
  cases l with
  | nil => exact stop (recycle held use _) _
  | cons p l =>
    have u := recycle held use p
    exact stop (stop (suffix u _) _) _

theorem nonleaf (s : Begins w)
    (g : ∀ {z}, Stop c (t ⋄ t) z → Stop c (t ⋄ t) (t ⋄ z)) :
    Stop c (t ⋄ t) (run a b t (last w)) := by
  induction w with
  | leaf i => match i with | none => exact (s rfl).elim
  | fork x y l r =>
    cases x with
    | fork => exact stop (l (by intro a;cases a)) _
    | leaf =>
      cases y with
      | leaf => exact ⟨[],.done⟩
      | fork => exact g (r (by intro a;cases a))

theorem loop (h : First P) (v : Path (rule P) (q ⋄ q) (.u ⋄ a ⋄ q))
    (f : ∀ {W z}, Sim (rule P) W q z → End (rule P) W (q ⋄ q) (q ⋄ z) q z)
    (act : On (rule P) ((q ⋄ q) ⋄ (q ⋄ q)) e n) : False := by
  let r := q ⋄ q
  let W := r ⋄ r
  suffices s : Stop (rule P) W (B P q r ⋄ (a ⋄ r) ⋄ r) from
    repeatHead fire s (ap v r) (pack act)
  obtain ⟨w,L,rfl,g⟩ := h
  apply feedStop v f
  apply nonleaf g
  intro C held
  obtain ⟨_,h⟩ := feedStop v f (t:=C) (W:=W) (send w held)
  exact ⟨_,SingleArity.trans (ap v C) (.more fire h)⟩

end FrontierResearch.SingleTwinLoop

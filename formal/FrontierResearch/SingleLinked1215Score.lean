import FrontierResearch.SingleLinked1215Base

/-! A positional test on head reducts before a supplied stack is used. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleFollow SingleFollowHead SingleTimeBase
open SingleRightForm SingleRightTrack

variable {p q t a b z : Raw} {e r s : List Raw} {i j m n N : Nat} {k : Int}

/-- Cost is local to each right edge. The continuing activation is at the
same stack but its cost is intentionally not part of that bound. -/
theorem continueTo (h : Entry rule N t r p e) (a : On rule t r m) :
    ∃ i, On rule p e i := by
  induction h with
  | hit => exact ⟨_,a⟩
  | left _ ih =>
    obtain ⟨_,v⟩ := ih
    exact ⟨_,.left v⟩
  | right _ u _ ih =>
    obtain ⟨_,v⟩ := ih
    exact ⟨_,.right u v⟩

theorem retain (h : Entry rule N t r p e) (pos : r.length < e.length) (u : Path rule p q) :
    Entry rule N t r q e := by
  induction u with
  | done => exact h
  | more d _ ih =>
    rcases advance d h (Nat.le_of_lt pos) with ⟨_,rfl⟩ | w
    · exact False.elim (Nat.lt_irrefl _ pos)
    exact ih w

/-- A proof of Cap t p k gives an upper bound k for every route in p to a
selected t, provided no shorter positive pair exists. Each node can itself
be the target. An applied U with one stored operand always loses one. -/
inductive Cap (t : Raw) : Raw → Int → Prop
  | absent {v : Raw} {d : Int} : v ≠ t → ¬Below t v → Cap t v d
  | base {v : Raw} {d : Int} : ¬Below t v → 0 ≤ d → Cap t v d
  | fork {v w : Raw} {d : Int} :
      (v ⋄ w = t → 0 ≤ d) → Cap t v (d+1) → Cap t w (d-1) → Cap t (v ⋄ w) d
  | one {v w : Raw} {d : Int} :
      (.u ⋄ v ⋄ w = t → 0 ≤ d) → Cap t (.u ⋄ v) (d+1) → Cap t w (d+1) →
      Cap t (.u ⋄ v ⋄ w) d
  | drop {v w : Raw} {d : Int} :
      (.k ⋄ v ⋄ w = t → 0 ≤ d) → Cap t (.k ⋄ v) (d+1) → Cap t (.k ⋄ v ⋄ w) d

theorem score (test : Cap t p k) (h : Entry rule N t r p e) (a : On rule t r m) :
    Earn N ∨ (e.length : Int) ≤ r.length + k := by
  induction test generalizing e with
  | absent neq no =>
    rcases location h with ⟨eq,_⟩|g
    · exact (neq eq).elim
    exact (no g).elim
  | base no l =>
    rcases location h with ⟨_,rfl⟩|g
    · exact .inr (by omega)
    exact (no g).elim
  | fork hit _ _ left right =>
    rcases first h with ⟨eq,rfl⟩|v|⟨_,_,cost,f,g⟩
    · exact .inr (by have := hit eq;omega)
    · exact (left v).imp_right (by simp only [List.length_cons];intro;omega)
    obtain ⟨_,act⟩ := continueTo g a
    rcases SingleRightEvent.trace f act with earlier|bound
    · exact .inl (grow earlier cost)
    exact (right g).imp_right (by have := bound.1;intro;omega)
  | one hit _ _ left right =>
    rcases first h with ⟨eq,rfl⟩|v|⟨_,_,_,f,g⟩
    · exact .inr (by have := hit eq;omega)
    · exact (left v).imp_right (by simp only [List.length_cons];intro;omega)
    cases casesPass f with
    | step d => exact (nu d).elim
    | one => exact (right g).imp_right (by simp only [List.length_cons];intro;omega)
  | drop hit _ left =>
    rcases first h with ⟨eq,rfl⟩|v|⟨_,_,_,f,_⟩
    · exact .inr (by have := hit eq;omega)
    · exact (left v).imp_right (by simp only [List.length_cons];intro;omega)
    exact (excludes ⟨_,.done⟩ f).elim

theorem plain (t : Raw) (l : 0 ≤ k) : Cap t t k :=
  .base (fun v => Nat.lt_irrefl _ (larger v)) l

theorem half (t : Raw) (l : 1 ≤ k) : Cap t (.u ⋄ t) k :=
  .fork (fun _ => by omega) (.base (by intro g;cases g) (by omega)) (plain _ (by omega))

theorem squareU (t : Raw) : Cap t (Q (.u ⋄ t)) 0 :=
  .one (fun _ => by omega) (half _ (by omega)) (half _ (by omega))

theorem tripleU (t : Raw) : Cap t (R (.u ⋄ t)) 0 :=
  .one (fun _ => by omega) (half _ (by omega))
    (.one (fun _ => by omega) (half _ (by omega)) (half _ (by omega)))

/-- Any positive individual pass with this residual gives a strictly
earlier event than a pair whose cost is bounded strictly by N. -/
theorem shorter (h : Pass rule p t e r n) (a : On rule t r m)
    (u : Path rule (p ⋄ t) q) (test : Cap t q 0) (pos : r.length < e.length) :
    Earn n := by
  have w := retain (.right (Nat.le_refl n) h .hit) pos u
  exact (score test w a).resolve_right (by omega)

def Both (t : Raw) :=
  (∃ q, Path rule (Q t) q ∧ Cap t q 0) ∧ (∃ w, Path rule (R t) w ∧ Cap (Q t) w 0)

theorem descend (h : Pass rule t (Q t) e s i) (g : Pass rule t t s r j)
    (a : On rule t r m) (pos : r.length < e.length) (test : Both t) : Earn (i+j) := by
  obtain ⟨⟨_,u,c⟩,⟨_,v,d⟩⟩ := test
  by_cases p : s.length < e.length
  · exact grow (shorter h (.right g a) v d p) (Nat.le_add_right _ _)
  exact grow (shorter g a u c (by omega)) (Nat.le_add_left _ _)

theorem paired (u : Path rule (Q t) (R (.u ⋄ t))) (v : Path rule (R t) (R (.u ⋄ Q t))) :
    Both t := ⟨⟨_,u,tripleU _⟩,⟨_,v,tripleU _⟩⟩

/-- The global input to this reduction has a smaller scope than Q004.
The evaluation of Both need not terminate on a fixed t. -/
theorem reduction
    (test : ∀ t, Live rule t → ¬SingleRightFilter.Guard t →
      (∀ q, Path rule (Q t) q → Below t q) →
      (∀ w, Path rule (R t) w → Below t w) → Both t) :
    ¬Complete (LastBlock.basis rule) := by
  apply SingleRightFilter.fourth
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    rintro ⟨t,_,_,_,_,_,_,_,l,p,g,a,pos,_,s,_,le,_,sp⟩
    have b := test t ⟨_,_,a⟩ (SingleRightFilter.avoid sp (by omega))
      (fun _ => square p g pos s) (fun _ => linked p g pos)
    exact ih _ l (descend p g a pos b)

end FrontierResearch.SingleLinked1215

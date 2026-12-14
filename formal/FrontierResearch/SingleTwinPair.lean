import FrontierResearch.SingleTwinLoop

/-! Cancel every internal positive edge of a perfect tree against the next edge. -/
namespace FrontierResearch.SingleTwinPair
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

open SingleTwinForm SingleTwinEnd SingleTwinLoop SingleTwinSide

theorem pay (h : First P) (a : Bound P q q e s i) (k : e.length = s.length+1)
    (w : Pass (rule P) q q e s i) (act : On (rule P) q s m)
    (p : Pass (rule P) (q ⋄ q) (q ⋄ q) l e j) : l.length < e.length := by
  have z := a.2 k (W:=(q ⋄ q) ⋄ (q ⋄ q)) (ident q) (ident q)
  have v : On (rule P) (q ⋄ q) e (i+m) := .right w act
  rcases z.2 with g|⟨s,_⟩|⟨s,_⟩|⟨d,_,s,_⟩
  · exact (cannot g v).elim
  · exact (excludes ⟨_,s⟩ p).elim
  · obtain ⟨_,_,g⟩ := drop s p
    cases g with
    | step y => exact (nu y).elim
    | one u =>
      have z := secondLoss u
      obtain ⟨_,_,rfl,_⟩ := h
      simp only [List.length_cons] at z ⊢
      omega
  exact (loop h s (fun y => (a.2 k (ident q) y).2) (.right p v)).elim

theorem pair (h : First P) (ih : Upper P N) (b : n<N)
    (u : Walk (rule P) a f t (node i) thd e r n)
    (v : On (rule P) t r m) :
    e.length ≤ r.length+1 ∧
    (e.length = r.length+1 → ∀ {l j},
      Pass (rule P) (run a f t (node i)) (run a f t (node i)) l e j → l.length < e.length) := by
  induction i generalizing e n with
  | zero =>
    change Walk _ _ _ _ (.leaf thd) _ _ _ _ at u
    cases u
    exact ⟨by omega,fun h => by exfalso;omega⟩
  | succ i ind =>
    change Walk _ _ _ _ (.fork (node i) (node i)) _ _ _ _ at u
    cases u with
    | left z =>
      have g := (ind b z).1
      rw [List.length_cons] at g
      exact ⟨by omega,fun h => by exfalso;omega⟩
    | @right _ _ _ _ _ _ _ mid _ n₁ n₂ p g =>
      obtain ⟨l,k⟩ := ind (by omega) g
      have c := ih (by omega) p (along g v)
      have d := c.1
      by_cases z : mid.length = r.length+1
      · have z' := k z p
        exact ⟨by omega,fun h => by exfalso;omega⟩
      exact ⟨by omega,fun m _ _ a => pay h c (by omega) p (along g v) a⟩

theorem boundBlock (h : First P) (ih : Upper P N) (b : n<N)
    (u : Walk (rule P) a f t (last w) thd e r n)
    (v : On (rule P) t r m) : e.length ≤ r.length + rho w := by
  induction w generalizing e n with
  | leaf =>
    cases u
    exact Nat.le_refl _
  | fork x y l j =>
    rw [rho]
    split
    · rename_i ok
      obtain ⟨i,eq⟩ := SingleShadowRho.power ok
      rw [eq] at u
      exact (pair h ih b u v).1
    rw [last] at u
    cases u with
    | left g =>
      have z := l b g
      rw [List.length_cons] at z
      omega
    | right p g =>
      have a := j (by omega) g
      have z := (ih (by omega) p (along g v)).1
      omega

def Fits : List Block → Prop
  | [] => True
  | w::P => rho w ≤ P.length+1 ∧ Fits P

theorem stackBound (h : First P) (ih : Upper P N) (b : n<N) (ok : Fits Q)
    (u : Walk (rule P) a f t (feed d Q) thd e r n) (v : On (rule P) t r m) :
    e.length ≤ r.length+2 ∨
      ∃ l, l.length=Q.length ∧ Walk (rule P) a f t d thd (l++e) r n := by
  induction Q generalizing d with
  | nil => exact .inr ⟨[],rfl,u⟩
  | cons w Q ind =>
    rw [Fits] at ok
    rcases ind (d:=.fork d (last w)) ok.2 u with le|⟨l,z,g⟩
    · exact .inl le
    cases g with
    | left y => exact .inr ⟨_::l,congrArg Nat.succ z,y⟩
    | right p y =>
      have l := boundBlock h ih (by omega) y v
      have q := (ih (by omega) p (along y v)).1
      rw [List.length_append] at q
      have := ok.1
      exact .inl (by omega)

theorem lose (h : First P) (ih : Upper P N) (b : n<N) (ok : Fits P)
    (u : Walk (rule P) a f t (front P) thd (z::x::e) r n) (v : On (rule P) t r m) :
    e.length ≤ r.length := by
  rcases stackBound (d:=gr) h ih b ok u v with le|⟨_,_,z⟩
  · simp only [List.length_cons] at le
    omega
  cases z

end FrontierResearch.SingleTwinPair

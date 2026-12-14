import FrontierResearch.SingleTwinEnd

/-! Compose on the repeated input, keeping its corresponding copy in both runs. -/
namespace FrontierResearch.SingleTwinJoin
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

open SingleTwinForm SingleTwinEnd

theorem join (h : Upper P N) (j₀ : Join P N) (k : i+j ≤ N)
    (u : Good P W q q' p p' (t::e) s i) (v : Done P W t t' q q' s r j)
    (sim : Sim (rule P) W t t') (a : On (rule P) t r m) :
    Done P W t t' (p ⋄ t) (p' ⋄ t') e r (i+j) := by
  cases u with
  | escape d g =>
    refine ⟨.escape (stop d _) ?_,.inl (stop d _)⟩
    intro i n
    rw [Nat.add_assoc]
    exact .left (g (through v.1 n))
  | step y z w =>
    rw [Nat.add_right_comm]
    exact move (.left y) (.left z) (j₀ (by omega) w v sim a)
  | k =>
    rw [Nat.add_comm]
    exact move .k .k v
  | u b f l =>
    rw [Nat.add_right_comm]
    exact ⟨.pair b sim f l v.1,.inr (.inr (.inr ⟨_,_,.done,.done⟩))⟩
  | @pair d d' y y' _ _ _ mid g f d₁ y₁ pass len w =>
    have x : Done P W t t' (d ⋄ t) (d' ⋄ t') mid r (f+j) := j₀ (by omega) w v sim a
    have target : Sim (rule P) W (B P y t) (B P y' t') :=
      substRow (front P) .k y₁ sim
    have z := (h (by omega) pass (through x.1 a)).2 (by simp only [List.length_cons,len]) target (.pair d₁ sim)
    rw [Nat.add_right_comm,Nat.add_assoc g]
    exact move fire fire (j₀ (by omega) z.1 x sim a)

theorem escaped (v : Pass (rule P) p t e r n) (s : Stop (rule P) W p') :
    Done P W t t' (p ⋄ t) (p' ⋄ t') e r n :=
  ⟨.escape (stop s _) (fun a => .right v a),.inl (stop s _)⟩

theorem outer (h : Upper P N) (ok : n<N)
    (u : Pass (rule P) (B P b t ⋄ (a ⋄ t)) t e r n)
    (act : On (rule P) t r m) :
    Bound P (.u ⋄ a ⋄ b) t e r (n+1) := by
  obtain ⟨g,f⟩ := h ok u act
  refine ⟨g,fun e W d z v w => ?_⟩
  rcases splitU v with r|⟨_,_,rfl,x,y⟩
  · rw [← fix a b t P] at u
    exact escaped (.two (.right u .here)) r
  exact move fire fire (f e (.pair (substRow _ .k y w) (.pair x w)) w)

theorem inner (h : Upper P N) (j₀ : Join P N) (k : i+j<N)
    (v : Pass (rule P) (B P b t) (a ⋄ t) (t::e) s i)
    (u : Pass (rule P) a t s r j) (act : On (rule P) t r m) :
    Bound P (.u ⋄ a ⋄ b) t e r (i+j+1) := by
  obtain ⟨g,f⟩ := h (by omega) v (.right u act)
  obtain ⟨g',f'⟩ := h (by omega) u act
  simp only [List.length_cons] at g f
  refine ⟨by omega,fun be W d z vv w => ?_⟩
  rcases splitU vv with r|⟨_,_,rfl,x,y⟩
  · have b' := v
    rw [← fix a b t P] at b'
    exact escaped (.two (.left (.right b' (.right u .here)))) r
  have a₁ := f' (by omega) x w
  have b₁ := f (by omega) (substRow _ .k y w) (.pair x w)
  exact move fire fire (j₀ k b₁.1 a₁ w act)

end FrontierResearch.SingleTwinJoin

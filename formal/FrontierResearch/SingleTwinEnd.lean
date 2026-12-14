import FrontierResearch.SingleTwinForm

/-! Matching certificates of maximal gain with paired head shapes. -/
namespace FrontierResearch.SingleTwinEnd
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

open SingleTwinForm

def Forms (c : Row) (p p' t t' : Raw) : Prop :=
  (Path c p (.k ⋄ t) ∧ Path c p' (.k ⋄ t')) ∨
  (Path c p (.u ⋄ t) ∧ Path c p' (.u ⋄ t')) ∨
  ∃ a b, Path c p (.u ⋄ a ⋄ t) ∧ Path c p' (.u ⋄ b ⋄ t')

def End (c : Row) (W p p' t t' : Raw) := Stop c W p' ∨ Forms c p p' t t'

theorem earlier (d : Step c p q) (d' : Step c p' q')
    (u : End c W q q' t t') : End c W p p' t t' := by
  rcases u with h|⟨s,v⟩|⟨s,v⟩|⟨x,y,s,v⟩
  · exact .inl (restore d' h)
  · exact .inr (.inl ⟨.more d s,.more d' v⟩)
  · exact .inr (.inr (.inl ⟨.more d s,.more d' v⟩))
  exact .inr (.inr (.inr ⟨_,_,.more d s,.more d' v⟩))

def Ferries (c : Row) (p t : Raw) (e r : List Raw) (n : Nat) :=
  ∀ {i}, On c t r i → On c p e (n+i)

inductive Good (P : List Block) (W t t' : Raw) :
    Raw → Raw → List Raw → List Raw → Nat → Prop
  | escape {p p' : Raw} {e r : List Raw} {n : Nat} :
      Stop (rule P) W p' → Ferries (rule P) p t e r n → Good P W t t' p p' e r n
  | step {p p' q q' : Raw} {e r : List Raw} {n : Nat} :
      Step (rule P) p q → Step (rule P) p' q' → Good P W t t' q q' e r n →
      Good P W t t' p p' e r (n+1)
  | k {y : Raw} {e : List Raw} :
      Good P W t t' (.k ⋄ t) (.k ⋄ t') (y::e) e 1
  | u {y z : Raw} {e r : List Raw} {n : Nat} :
      Sim (rule P) W t t' → Pass (rule P) (B P y z) (t ⋄ z) (z::e) r n → r.length=e.length →
      Good P W t t' (.u ⋄ t) (.u ⋄ t') (y::z::e) (z::r) (n+1)
  | pair {a a' b b' y : Raw} {e r s : List Raw} {n m : Nat} :
      Sim (rule P) W a a' → Sim (rule P) W b b' →
      Pass (rule P) (B P b y) (a ⋄ y) (y::e) s n → s.length=e.length →
      Good P W t t' a a' (y::s) r m →
      Good P W t t' (.u ⋄ a ⋄ b) (.u ⋄ a' ⋄ b') (y::e) r (n+m+1)

theorem through (g : Good P W t t' p p' e r n) : Ferries (rule P) p t e r n := by
  induction g with
  | escape _ f => exact f
  | step a _ _ ih =>
    intro j v
    rw [Nat.add_right_comm]
    exact SingleFollow.push a (ih v)
  | k => exact fun v => .right .k v
  | u _ g => exact fun v => .right (first g) v
  | pair _ _ v _ _ ih =>
    intro j w
    rw [Nat.add_right_comm,Nat.add_assoc _ _ j,← Nat.add_right_comm _ 1]
    exact .left (.right (first v) (ih w))

def Done (P : List Block) (W t t' p p' : Raw) (e r : List Raw) (n : Nat) :=
  Good P W t t' p p' e r n ∧ End (rule P) W p p' t t'

theorem move (v : Step (rule P) p q) (v' : Step (rule P) p' q')
    (a : Done P W t t' q q' e r n) : Done P W t t' p p' e r (n+1) :=
  ⟨.step v v' a.1,earlier v v' a.2⟩

def Bound (P : List Block) (p t : Raw) (e r : List Raw) (n : Nat) :=
  e.length ≤ r.length+1 ∧
    (e.length = r.length+1 → ∀ {W p' t'}, Sim (rule P) W p p' → Sim (rule P) W t t' →
      Done P W t t' (p ⋄ t) (p' ⋄ t') e r n)

def Upper (P : List Block) (N : Nat) := ∀ {i j p t e r}, i<N →
  Pass (rule P) p t e r i → On (rule P) t r j → Bound P p t e r i

def Join (P : List Block) (N : Nat) := ∀ {i j k W p p' q q' t t' e s r},
  i+j<N → Good P W q q' p p' (t::e) s i → Done P W t t' q q' s r j →
  Sim (rule P) W t t' → On (rule P) t r k →
  Done P W t t' (p ⋄ t) (p' ⋄ t') e r (i+j)

end FrontierResearch.SingleTwinEnd

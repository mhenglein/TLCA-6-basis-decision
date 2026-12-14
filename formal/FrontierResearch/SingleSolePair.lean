import FrontierResearch.SingleSoleApply

/-! A balanced word with no LL is alternating. A pair of L letters supplies adjacent copies of the same argument. -/
namespace FrontierResearch.SingleSolePair
open T SingleWire SingleLength SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers)
open SingleBlankTrigger (cost)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleSoleBase (Data)
open SingleSoleFire (fire basic)
variable {F G : T (n+1) → T (n+1)}
open SingleSoleStages (change)
open SingleBalance (Balanced)
open SingleShortBlock (test)

inductive Pair : Word → Prop
  | initial : Pair (.L .start)
  | later {w : Word} : Pair (.L (.L w))
  | left {w : Word} : Pair w → Pair (.L w)
  | right {w : Word} : Pair w → Pair (.D w)

def EndL (w : Word) := w=.start ∨ ∃ v, w=.L v

theorem split (u : Balanced w d) :
    Pair w ∨ ((d=0 ∨ (d=1 ∧ EndL w)) ∧ (w=.start ∨ test 0 0 w=true)) := by
  induction u with
  | start => exact .inr ⟨.inr ⟨rfl,.inl rfl⟩,.inl rfl⟩
  | @L w d _ ih =>
    rcases ih with h|⟨t,e⟩
    · exact .inl (.left h)
    rcases t with rfl|⟨_,rfl|⟨v,rfl⟩⟩
    · rcases e with rfl|b
      · rename_i l;cases l
      exact .inr ⟨.inr ⟨rfl,.inr ⟨_,rfl⟩⟩,.inr b⟩
    · exact .inl .initial
    exact .inl .later
  | @D w d _ ih =>
    rcases ih with h|⟨t,e⟩
    · exact .inl (.right h)
    rcases t with k|⟨k,t⟩
    · cases k
    refine .inr ⟨.inl (by omega),.inr ?_⟩
    rcases t with rfl|⟨v,rfl⟩
    · rfl
    rcases e with e|e
    · contradiction
    change test 0 0 v=true at e
    rw [test,e,Bool.or_true]

theorem has (c : Data s) : Pair s.w := by
  rcases split c.balance with h|⟨_,e|e⟩
  · exact h
  · exact (c.hasD 0 e).elim
  rw [c.short] at e;contradiction

def Twin {n : Nat} (s : Spec) (w : Word) (i j : Nat) : Prop :=
  ∀ p x z : T n, ∃ u, Added x i u ∧
    Added (u ⬝ p ⬝ p) j (spell (U s ⬝ p) x w ⬝ z)

theorem twins (c : Data s) (n : Nat) (h : Pair w) : ∃ i j, Twin (n := n) s w i j := by
  induction h with
  | initial =>
    refine ⟨1,0,fun p x z => ⟨x ⬝ spell p (spell p z s.w) s.w,.push (.same (.refl _)) (.refl _),.same ?_⟩⟩
    exact (fire c p _ z).trans (.ap (fire c p x _) (.refl _))
  | @later w =>
    refine ⟨cost w 1+1,0,fun p x z => ⟨_,SingleBlankTrigger.trigger (basic c p)
      w x (spell p (spell p z s.w) s.w),.same ?_⟩⟩
    exact (fire c p _ z).trans (.ap (fire c p _ _) (.refl _))
  | left _ ih =>
    obtain ⟨i,j,f⟩ := ih
    refine ⟨i,j+1,fun p x z => ?_⟩
    obtain ⟨u,b,e⟩ := f p x (spell p z s.w)
    exact ⟨u,b,.push e (fire c _ _ _)⟩
  | right _ ih =>
    obtain ⟨i,j,f⟩ := ih
    refine ⟨i,j+1,fun p x z => ?_⟩
    obtain ⟨u,b,e⟩ := f p x (U s ⬝ p)
    exact ⟨u,b,.push e (.refl _)⟩

end FrontierResearch.SingleSolePair

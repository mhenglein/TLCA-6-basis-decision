import FrontierResearch.SingleOneDelay

/-! Exactly one leading copy and any positive number trailing. After three syntactic checks the same unbounded gain test works for all words. -/
namespace FrontierResearch.SingleOneCriterion
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
variable {s : Spec}

open SingleOneGain (Data)
open SingleShortBlock (doubleEnd test)
open SingleHot (HasD power)
open SingleBalance (score)
open SinglePump (Deep)
open SingleNet (Beats)
open LastBlock (basis)

theorem sufficient (v : Data s) (u : Deep (row s)) : Complete (basis (row s)) := by
  have f := SingleOneDepth.all v u
  obtain ⟨j,d⟩ := SingleOneTail.count v.hasD v.route
  have p : SingleWordPeel.Supply s :=
    ⟨SingleOneDelay.delay v f,SingleWordChain.pack v.balance f d⟩
  exact SingleOnePass.complete p j (SingleOnePass.recoverBoth v.one v.hasD p v.route)

theorem casesD (w : Word) : (∃ i, w = power i) ∨ HasD w := by
  induction w with
  | start => exact .inl ⟨0,rfl⟩
  | D => right;intro i;cases i <;> intro h <;> cases h
  | L w ih =>
    rcases ih with ⟨i,rfl⟩|e
    · exact .inl ⟨i+1,rfl⟩
    right
    intro i h
    cases i with
    | zero => cases h
    | succ i => exact e i (Word.L.inj h)

def Checks (s : Spec) :=
  doubleEnd s.w = false ∧ test 1 s.r s.w = false ∧ ∃ d, score s.w = some (d+1)

theorem necessary (h : s.m = 1) (u : Complete (basis (row s))) : Checks s := by
  refine ⟨?_,?_,SingleWordTest.necessary u⟩
  · cases e : doubleEnd s.w with
    | false => rfl
    | true =>
      obtain ⟨v,t⟩ := SingleOneTail.twoD e
      unfold row at u
      rw [t] at u
      exact (SingleEnding.ending _ _ .dd u).elim
  · cases e : test 1 s.r s.w with
    | false => rfl
    | true =>
      unfold row at u
      rw [h] at u
      exact (SingleShortBlock.reject (Nat.le_refl _) e u).elim

theorem converse (h : s.m = 1) (c : Checks s) (u : Deep (row s)) :
    Complete (basis (row s)) := by
  rcases casesD s.w with ⟨i,e⟩|j
  · have r : row s = SingleMany.rule 1 (i+1) s.r := by
      cases s with
      | mk m r w =>
        change m = 1 at h
        change w = _ at e
        subst m w
        exact SingleWordDecision.same _ _ _
    rw [r]
    exact (SinglePowers.classify _ _ _).mpr (by omega)
  obtain ⟨x,y,d,b⟩ := c
  obtain ⟨a,e⟩ := SingleOneTail.route _ _ x y
  obtain ⟨v⟩ := SingleOneGain.choose h e j (SingleBalance.sound b)
  exact sufficient v u

theorem criterion (h : s.m = 1) :
    Complete (basis (row s)) ↔ Checks s ∧ Beats (row s) (J s) (D s+R s) := by
  refine ⟨fun u => ⟨necessary h u,SingleNet.required u _ _ (positive _)⟩,?_⟩
  rintro ⟨c,g⟩
  obtain ⟨_,b⟩ := c.2.2
  exact converse h c ((SingleWordDepth.criterion (SingleBalance.sound b)).mpr g)

theorem direct (h : s.m = 1) (x : doubleEnd s.w = false) (y : test 1 s.r s.w = false)
    (e : score s.w = some (d+1)) (u : R s < d+1) : Complete (basis (row s)) :=
  converse h ⟨x,y,d,e⟩ (SingleWordDepth.direct (SingleBalance.sound e) u)

def depth (s : Spec) := (D s + R s) / J s + 1

theorem threshold (s : Spec) : D s+R s < J s*depth s := by
  rw [depth,Nat.mul_succ]
  have j : 0 < J s := positive _
  have e := Nat.mod_add_div (D s+R s) (J s)
  have b := Nat.mod_lt (D s+R s) j
  omega

theorem least (s : Spec) (g : D s+R s < J s*n) : depth s ≤ n := by
  exact (Nat.div_lt_iff_lt_mul (show 0 < J s from positive _)).mpr
    (by rw [Nat.mul_comm];exact g)

theorem projection (h : s.m = 1) :
    Complete (basis (row s)) ↔ Checks s ∧
      Represents (basis (row s)) (SingleDepth.target (depth s)) := by
  refine ⟨fun u => ⟨necessary h u,u _⟩,?_⟩
  rintro ⟨c,g⟩
  exact (criterion h).mpr ⟨c,_,_,SingleNet.bare g,by rw [Nat.sub_zero];exact threshold s⟩

end FrontierResearch.SingleOneCriterion

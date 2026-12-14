import FrontierResearch.SingleRightEvent

/-! Exclude guarded spines and locate a live receiver. -/
namespace FrontierResearch.SingleRightFilter
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (basis)
open SingleRightForm
variable {a b t z p q x y : Raw} {e r s l : List Raw} {i j k n m N : Nat}

open SingleRightTrack SingleRightEvent

inductive Guard : Raw → Prop
  | k {a : Raw} : Guard (.k ⋄ a)
  | u {a : Raw} : Guard (.u ⋄ a)
  | name (i : V 2) : Guard (.name i)
  | step {p q : Raw} : Step rule p q → Guard q → Guard p
  | left {p q : Raw} : Guard p → Guard (.u ⋄ p ⋄ q)
  | right {p q : Raw} : (∀ {a e r n}, Pass rule q a e r n → e.length < r.length) →
      Guard (.u ⋄ p ⋄ q)

theorem avoid (h : Spine t p e r n k) (l : k ≤ 1) : ¬ Guard p := by
  induction h with
  | step s _ _ ih =>
    intro g
    cases g with
    | k => exact stuckK s
    | u => exact nu s
    | name => cases s
    | step d h => cases SingleSuffix.unique s d; exact ih l h
    | left | right => exact stuckU s
  | k | u => intro g; cases g with | step s => cases s
  | inner v eq _ _ _ ih =>
    intro g
    cases g with
    | step s => exact stuckU s
    | left f => exact ih (by omega) f
    | right f =>
      have a := f v
      rw [List.length_cons] at a
      omega

def LiveSide (t : Raw) (k : Nat) :=
  ∃ a b e s n i, i≤k ∧ Live rule b ∧ Pass rule b (a ⋄ t) (R t::e) s n ∧
    s.length=e.length+i ∧ After rule (b ⋄ (a ⋄ t)) (a ⋄ t) ∧ Later rule (R t) (a ⋄ t)

theorem receiver (s : Spine t p e r n k) (v : Live rule p) : LiveSide t k := by
  induction s with
  | step d _ _ ih =>
    obtain ⟨_,_,a⟩ := v
    obtain ⟨_,_,l⟩ := take d a
    exact ih ⟨_,_,l⟩
  | k => exact (noK v).elim
  | u => exact (noU v).elim
  | inner w z g l _ ih =>
    obtain ⟨_,_,a⟩ := v
    rcases parts a with u|⟨_,_,_,_,_,b⟩
    · rcases parts u with y|⟨_,_,_,_,_,t⟩
      · cases y
      obtain ⟨_,_,_,_,_,_,k,o⟩ := ih ⟨_,_,t⟩
      exact ⟨_,_,_,_,_,_,by omega,o⟩
    exact ⟨_,_,_,_,_,_,by omega,⟨_,_,b⟩,w,z,g,l⟩

theorem filter (h : Complete (basis rule)) :
    ∃ t k, k≤1 ∧ Live rule t ∧ Live rule (Q t) ∧ Live rule (R t) ∧
      ahead t t ∧ ¬Guard t ∧ LiveSide t k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,g,u,a,_,_,s,_,h,l,z⟩ := necessary h
  have q := Active.right u a
  exact ⟨_,_,by omega,⟨_,_,a⟩,⟨_,_,q⟩,⟨_,_,.right g q⟩,l,avoid z (by omega),receiver z ⟨_,_,a⟩⟩

theorem blockedK (v : Path rule b (.k ⋄ z)) : Guard (.u ⋄ a ⋄ b) :=
  .right (fun g => (excludes ⟨_,v⟩ g).elim)

theorem blockedU (v : Path rule b (.u ⋄ z)) : Guard (.u ⋄ a ⋄ b) := by
  apply Guard.right
  intro x e r n g
  obtain ⟨_,_,w⟩ := SingleTwinLoop.drop v g
  cases casesPass w with
  | step y => exact (nu y).elim
  | one => simp only [List.length_cons];omega

theorem fourth (no : ∀ n, ¬ Earn n) :
    ¬ Complete (basis SingleFourthCases.rightTriple) := by
  intro h
  obtain ⟨_,u⟩ := necessary h
  exact no _ u

end FrontierResearch.SingleRightFilter

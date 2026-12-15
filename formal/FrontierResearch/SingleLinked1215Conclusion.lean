import FrontierResearch.SingleLinked1215NoLayer

/-! For U a b z → b (a z) (z (z z)) the two linked, activated
passes cannot gain a stack position in total. The four-copy consequence uses
the earlier finite shape reduction, with no eta rule. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open LastBlock (basis)

theorem neverEarn (n : Nat) : ¬Earn n := bySole (onlyLayers noLayer) n

/-- The actual output of the first pass must be the input of the
second. The selected final t must supply X from its own occurrences. -/
theorem linkedBound (first : Pass rule t (t ⋄ t) e s i)
    (second : Pass rule t t s r j) (active : On rule t r m) :
    e.length ≤ r.length :=
  allLinked neverEarn first second active

theorem noPositive (n : Nat) : ¬Full n := fullByLayers noLayer n

/-- The ordinary activated gain is at most one, even for open
operators, open operands and arbitrary stack entries. -/
theorem singleBound (f : Pass rule p t e r i) (a : On rule t r m) :
    e.length ≤ r.length+1 :=
  (upper (neverEarn i) (Nat.le_refl _) f a).1

theorem noProjectionPass : ¬Pass rule p X [F,F] [] n :=
  fun u => neverEarn n (SingleRightEvent.projection u)

theorem incomplete : ¬Complete (basis SingleFourthCases.rightTriple) :=
  closedByLayers noLayer

theorem noDepthTwo : ¬Represents (basis rule) (SingleDepth.target 2) :=
  fun h => incomplete ((SingleCriterion.criterion
    ⟨true,[],[],.fork SingleShape.dot SingleFourWitness.sq,[]⟩).mpr ⟨.inl rfl,h⟩)

/-- No pure program on K,U performs the indicated grouped projection. -/
theorem noClosedProgram (pure : SingleStore.closed p) :
    ¬Path rule (p ⋄ F ⋄ X ⋄ X) F :=
  fun h => noDepthTwo ((SingleProbe.exact_test rule 2).mpr ⟨p,pure,h⟩)

open SingleFourthCases (leftTriple)


/-- The two older parameters each occur once and the last one four
times. The four extra shapes are literal trees. -/
theorem four {c : TriadRows.Row} (older : SingleShape.once c)
    (count : SingleDecision.copies c = 4) :
    Complete (basis c) ↔
      (∃ i ps qs r, c = SingleRetract.row i ps qs r) ∨
      c = SingleTail.row SingleFourWitness.front ∨ c = SingleTail.row SingleFourWitness.back ∨
      c = SingleTail.row SingleFourWitness.inner ∨ c = leftTriple := by
  rw [SingleFourth.reduce older count]
  constructor
  · rintro (h|f|b|a|l|⟨_,yes⟩)
    · exact .inl h
    · exact .inr (.inl f)
    · exact .inr (.inr (.inl b))
    · exact .inr (.inr (.inr (.inl a)))
    · exact .inr (.inr (.inr (.inr l)))
    exact (incomplete yes).elim
  rintro (h|f|b|a|l)
  · exact .inl h
  · exact .inr (.inl f)
  · exact .inr (.inr (.inl b))
  · exact .inr (.inr (.inr (.inl a)))
  exact .inr (.inr (.inr (.inr (.inl l))))

end FrontierResearch.SingleLinked1215

import FrontierResearch.SingleLinked1215Conclusion

/-! Sharpness and direct beta statements with the two inert names fixed. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- The linked bound is attained with an active final origin. -/
theorem sharpLinked :
    ∃ i j m,
      Pass rule seed (Q seed) [caps 7 .k] [caps 7 .k] i ∧
      Pass rule seed seed [caps 7 .k] [caps 7 .k] j ∧
      On rule seed [caps 7 .k] m := by
  obtain ⟨_,g⟩ := seedPass (z:=Q seed) (seedReturns .done) [caps 7 .k]
  obtain ⟨_,h⟩ := seedPass (z:=seed) .done [caps 7 .k]
  obtain ⟨_,u⟩ := liveFrom (z:=caps 7 .k) (by repeat constructor) readEnd
  exact ⟨_,_,_,g,h,u⟩

/-- The argument from beta-conversion to a raw grouped path is
valid at a bare inert result, without an extensionality principle. -/
theorem noBetaProgram (pure : SingleStore.closed p) :
    ¬Conv (interp rule p ⬝ interp rule F ⬝ interp rule X ⬝ interp rule X) (interp rule F) :=
  fun eq => noClosedProgram pure (SingleTrace.bare (p:=p ⋄ F ⋄ X ⋄ X) eq)

open T
def firstOfThree : T 0 := lam (lam (lam (var (some (some none)))))

theorem depthTwoBeta : Conv (SingleDepth.target 2) firstOfThree := by
  have c := k_one (n:=1) (FrontierResearch.k ⬝ var none)
  exact .lam (c.trans (.lam (k_one (n:=2) (var (some none)))))

theorem missingFirst : ¬Represents (LastBlock.basis SingleFourthCases.rightTriple)
    (lam (lam (lam (var (some (some none)))))) := by
  rintro ⟨_,built,eq⟩
  exact noDepthTwo ⟨_,built,eq.trans depthTwoBeta.symm⟩

end FrontierResearch.SingleLinked1215

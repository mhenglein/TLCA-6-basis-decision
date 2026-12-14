import FrontierResearch.SingleUnitTable

/-! Check every programmed position. Coincidences at small word sizes are handled separately. -/
namespace FrontierResearch.SingleUnitEntries
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleSoleBase (P)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (three)
open SingleUnitFrame (Frame A Z Ypos Hpos)
variable {b : Frame s}
open SingleUnitTable (start second top earlyY earlyH backB backV lateK lateU lateH yEntry hEntry YTable HTable)

theorem firstY (h : YTable b l) : Hit l 0 (k) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (0) (by unfold Z A;omega)
  unfold yEntry Z Ypos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem nextY (h : YTable b l) : Hit l 1 (second s) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (1) (by unfold Z A;omega)
  unfold yEntry Z Ypos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem thirdY (h : YTable b l) : Hit l 2 (start s) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (2) (by unfold Z A;omega)
  unfold yEntry Z Ypos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem lowY (h : YTable b l) : Hit l (Ypos s) (earlyY b) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (Ypos s) (by unfold Z Ypos A;omega)
  unfold yEntry Z Ypos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem forB (h : YTable b l) : Hit l (A s) (backB b) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (A s) (by unfold Z A;omega)
  unfold yEntry Z Ypos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem forV (h : YTable b l) : Hit l (A s+2) (backV b) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (A s+2) (by unfold Z A;omega)
  unfold yEntry Z Ypos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem forK (h : YTable b l) : Hit l (A s+4) (lateK b) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (A s+4) (by unfold Z A;omega)
  unfold yEntry Z Ypos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem forC (h : YTable b l) : Hit l (Z s-1) (top b) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (Z s-1) (by unfold Z A;omega)
  unfold yEntry Z Ypos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem forU (h : YTable b l) : Hit l (Z s) (lateU b) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (Z s) (by unfold Z A;omega)
  unfold yEntry Z Ypos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem firstH (h : HTable b l) : Hit l 0 (start s) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (0) (by unfold Z A;omega)
  unfold hEntry Hpos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem during (h : HTable b l) : Hit l (P s-1) (start s) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (P s-1) (by unfold Z A;omega)
  unfold hEntry Hpos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem lowH (h : HTable b l) : Hit l (Hpos s) (earlyH b) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (Hpos s) (by unfold Z Hpos A;omega)
  unfold hEntry Hpos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

theorem forH (h : HTable b l) : Hit l (A s+2) (lateH b) := by
  have g := SingleBlankTrigger.range s
  have u := three b.c
  have e := h (A s+2) (by unfold Z A;omega)
  unfold hEntry Hpos A at e
  simp (disch := omega) only [if_neg] at e
  exact e

end FrontierResearch.SingleUnitEntries

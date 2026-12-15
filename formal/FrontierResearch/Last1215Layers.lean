import FrontierResearch.Last1215Detector

/-! Five links leave a gap of five when the two extracted operators
are wrong. The program test uses that gap without a size limit on U. -/
namespace FrontierResearch.Last1215
open SingleTrace SingleFollow SingleFollowHead SingleTimeBase
open SingleArity (trans)
open SingleYield (ap)
open TriadRows (Row kr gr hole)

variable {c d f : Row} {a b z p q t x : Raw} {e r s : List Raw} {N n m : Nat}

variable {i : Int}
abbrev wrapped (d : Row) := pad Body.fork kRow 6 d
abbrev sequence (n : Nat) := layers Body.fork kRow gRow hole n
def Ready (c : Row) (a b z : Raw) :=
  Path c (run a b z kRow) .k ∧ Path c (run a b z gRow) .u

theorem six (ih : IH c N) (s : Score c N a b z d i) (l : 0 ≤ i) :
    Score c N a b z (wrapped d) (i+6) :=
  padScore ih 6 s l

theorem joinTwo (ih : IH c N) (f₁ : Score c N a b z d (i+5))
    (f₂ : Score c N a b z f (i+3)) :
    Score c N a b z (.fork d (.fork d f)) (i+5) := by
  have a₁ : Score c N a b z (.fork d f) (i+4) :=
    Score.raise (fork ih f₁ f₂) (by omega)
  intro e r n m w h l
  have := fork ih f₁ a₁ w h l
  omega

theorem badLink (ih : IH c N) (s : Score c N a b z d i) (l : 0 ≤ i)
    (bad : ¬Ready c a b z) :
    Score c N a b z (link d) (i+5) := by
  let v := wrapped d
  let A := probe v
  have h : Score c N a b z v (i+6) := six ih s l
  have t : Score c N a b z A (i+5) := probeScore ih h l
  change Score c N a b z (.fork A (.fork A (center v))) (i+5)
  by_cases kp : Path c (run a b z kRow) .k
  · by_cases test : Path c (run a b z A) .k
    · have lo : Score c N a b z (.fork gRow v) (i+5) := by
        refine Score.raise (combine (k := -1) (gCost ih) h ?_) (by omega)
        intro e r n m p y len
        have y' := detector kp (runPad a b z kRow 6 d) test
          (fun g => bad ⟨kp,g⟩) (ih p y len)
        omega
      have mid : Score c N a b z (.fork (.fork gRow v) (.fork hole hole)) (i+4) :=
        Score.raise (fork ih lo (square ih)) (by omega)
      have fin : Score c N a b z (.fork (.fork (.fork gRow v) (.fork hole hole))
          (.fork hole hole)) (i+3) := Score.raise (fork ih mid (square ih)) (by omega)
      exact joinTwo ih t fin
    have mid : Score c N a b z (center v) (i+5) :=
      Score.raise (centerScore ih h (by omega)) (by omega)
    have fin : Score c N a b z (.fork A (center v)) (i+5) :=
      Score.raise (held ih test t mid) (by omega)
    exact Score.raise (held ih test t fin) (by omega)
  have mid : Score c N a b z v i := padWeak ih 6 s l kp
  exact joinTwo ih t (Score.raise (centerScore ih mid l) (by omega))

theorem goodLink (ih : IH c N) (s : Score c N a b z d i) (l : 0 ≤ i)
    (good : Ready c a b z) :
    Score c N a b z (link d) (i+6) := by
  let v := wrapped d
  let A := probe v
  have h : Score c N a b z v (i+6) := six ih s l
  have t : Score c N a b z A (i+5) := probeScore ih h l
  have lo : Score c N a b z (.fork gRow v) (i+6) :=
    Score.raise (held ih (different good.2) (gCost ih) h) (by omega)
  have mid : Score c N a b z (.fork (.fork gRow v) (.fork hole hole)) (i+5) :=
    Score.raise (fork ih lo (square ih)) (by omega)
  have fin : Score c N a b z (.fork (.fork (.fork gRow v) (.fork hole hole))
      (.fork hole hole)) (i+4) := Score.raise (fork ih mid (square ih)) (by omega)
  have fin' : Score c N a b z (.fork A (center v)) (i+5) :=
    Score.raise (fork ih t fin) (by omega)
  change Score c N a b z (.fork A (.fork A (center v))) (i+6)
  exact Score.raise (fork ih t fin') (by omega)

theorem badSeq (ih : IH c N) (bad : ¬Ready c a b z) (n : Nat) :
    Score c N a b z (sequence n) (5*n) := by
  induction n with
  | zero => exact varScore
  | succ n h =>
    change Score c N a b z (link (sequence n)) _
    exact Score.raise (badLink ih h (by omega) bad) (by omega)

theorem goodSeq (ih : IH c N) (good : Ready c a b z) (n : Nat) :
    Score c N a b z (sequence n) (6*n) := by
  induction n with
  | zero => exact varScore
  | succ n h =>
    change Score c N a b z (link (sequence n)) _
    exact Score.raise (goodLink ih h (by omega) good) (by omega)

end FrontierResearch.Last1215

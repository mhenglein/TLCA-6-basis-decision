import FrontierResearch.SingleArbitrary1215Record
import FrontierResearch.SingleArbitrary1215Choice

/-! Open up one interpreted application. Here the translated operator is
literally at the head, which matters for reflection of nontermination. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

abbrev action (g a b : T n) := dispatch T.ap k g a b
abbrev mkState (g : T n) (i : Nat) (d : T n) := state T.ap k g i d

theorem openStar (h : Acts m g) (a b : T n) :
    Strict (star T.ap k g a b) (action g a b) := by
  let pairAB := record2 g a b
  let rel := betaMap n
  have u := readB h g pairAB
  have left := (rel.first (.refl k) u).trans (toSteps (readA h a b))
  have right := (rel.second (.refl k) u).trans (readB h a b)
  exact HaltCost.extend (runField h k (record2 g g pairAB))
    (rel.dispatch (.refl k) (toSteps (readA h g pairAB)) left right)

/-- One strictly advancing tag, including every residual copy of it. -/
theorem chooseStrict {s' b' c c' d' e e' f f' : T n} (h : Strict s s')
    (l₀ : Steps b b') (l₁ : Steps c c') (l₂ : Steps d d') (l₃ : Steps e e') (l₄ : Steps f f') :
    Strict (choice T.ap s b c d e f) (choice T.ap s' b' c' d' e' f') := by
  have v := toSteps h
  let r := betaMap n
  have w := v.app v
  have u := w.app v
  have a₀ := startLeft h (r.pad v 4 l₀)
  have a₁ := startLeft a₀ (r.pad w 3 l₁)
  have a₂ := startLeft a₁ (r.pad u 2 l₂)
  exact startLeft (startLeft (startLeft a₂ ((u.app v).app l₃)) l₄) v

theorem casesStrict {s' d' b' : T n} (g : T n) (h : Strict s s')
    (v : Steps d d') (w : Steps b b') :
    Strict (cases5 T.ap k g s d b) (cases5 T.ap k g s' d' b') := by
  let r := betaMap n
  let z := Steps.refl (k : T n)
  let l := Steps.refl g
  exact chooseStrict h (r.state z l 1 w) v (r.state z l 3 w)
    (r.state z l 4 (r.pair z l v w))
    (r.star z l (r.star z l (r.first z v) w) (r.star z l (r.second z v) w))

theorem actionLeft {a' : T n} (g : T n) (v : Strict a a') (b : T n) :
    Strict (action g a b) (action g a' b) :=
  casesStrict g (HaltCost.left v (tw 7))
    ((betaMap n).second (.refl k) (toSteps v)) (.refl b)

theorem switchState (h : Acts m g) (i : Nat) (d b : T n) :
    Strict (action g (mkState g i d) b) (cases5 T.ap k g (tw i) d b) :=
  casesStrict g (readA h (tw i) d) (readB h (tw i) d) (.refl b)

theorem run0 (h : Acts m g) (d b : T n) :
    Strict (action g (mkState g 0 d) b) (mkState g 1 b) :=
  HaltCost.extend (switchState h 0 d b) (branch0 _ _ _ _ _)

theorem run1 (h : Acts m g) (d b : T n) :
    Strict (action g (mkState g 1 d) b) d :=
  HaltCost.extend (switchState h 1 d b) (branch1 _ _ _ _ _)

theorem run2 (h : Acts m g) (d b : T n) :
    Strict (action g (mkState g 2 d) b) (mkState g 3 b) :=
  HaltCost.extend (switchState h 2 d b) (branch2 _ _ _ _ _)

theorem run3 (h : Acts m g) (d b : T n) :
    Strict (action g (mkState g 3 d) b) (mkState g 4 (record2 g d b)) :=
  HaltCost.extend (switchState h 3 d b) (branch3 _ _ _ _ _)

theorem run4 (h : Acts m g) (a b x : T n) :
    Strict (action g (mkState g 4 (record2 g a b)) x)
      (action g (action g a x) (action g b x)) := by
  have y := switchState h 4 (record2 g a b) x
  let r := betaMap n
  have z {a b c d : T n} (x : Steps a b) (y : Steps c d) := r.star (.refl k) (.refl g) x y
  have l := (z (toSteps (readA h a b)) (.refl x)).trans (toSteps (openStar h a x))
  have u := (z (readB h a b) (.refl x)).trans (toSteps (openStar h b x))
  have w := (z l u).trans (toSteps (openStar h _ _))
  exact HaltCost.extend y ((branch4 _ _ _ _ _).trans w)

theorem lawK (h : Acts m g) (a b : T n) :
    Strict (action g (action g (mkState g 0 k) a) b) a :=
  HaltCost.extend (actionLeft g (run0 h k a) b) (toSteps (run1 h a b))

theorem lawS (h : Acts m g) (a b x : T n) :
    Strict (action g (action g (action g (mkState g 2 k) a) b) x)
      (action g (action g a x) (action g b x)) := by
  have left := HaltCost.extend (actionLeft g (run2 h k a) b) (toSteps (run3 h a b))
  exact HaltCost.extend (actionLeft g left x) (toSteps (run4 h a b x))

end FrontierResearch.SingleArbitrary1215

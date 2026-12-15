import FrontierResearch.SingleArbitrary1215Interpreter
import FrontierResearch.SingleArbitrary1215Force

/-! Perform the first dispatch at each application node. The resulting
tree represents the same term and has its operator at the head. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

open Diagonal (Eqv numeral clI clB)
open Cancel (steps_conv)

def translate (g : T n) : CL → T n
  | .k => mkState g 0 k
  | .s => mkState g 2 k
  | .ap f z => action g (translate g f) (translate g z)

def observation (g : T n) (v : CL) := action g (translate g (.ap v .k)) k

theorem translated (h : Acts m g) (v : CL) : Steps (code T.ap k g v) (translate g v) := by
  induction v with
  | k | s => exact .refl _
  | ap _ _ a b =>
    exact ((betaMap n).star (.refl k) (.refl g) a b).trans (toSteps (openStar h _ _))

theorem observed (h : Acts m g) (v : CL) :
    Steps (test T.ap k g v) (observation g v) :=
  ((betaMap n).star (.refl k) (.refl g) (translated h (.ap v .k)) (.refl k)).trans
    (toSteps (openStar h _ _))

theorem necessary (h : Complete (input m)) :
    Conv (observation (ruleTerm m 2) m) k :=
  (steps_conv (observed (acts m 2) m)).symm.trans (forced h)

theorem congrAct (g : T n) (h : Conv a b) (v : Conv x y) :
    Conv (action g a x) (action g b y) :=
  (convMap n).dispatch (.refl k) (.refl g) h v

theorem advanceLeft (g : T n) (h : Conv a b) (x : T n) :
    Conv (action g a x) (action g b x) := congrAct g h (.refl x)

theorem respect (h : Acts m g) {v w : CL} (e : Eqv v w) :
    Conv (translate g v) (translate g w) := by
  induction e with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ p q => exact p.trans q
  | ap _ _ p q => exact congrAct g p q
  | k_rule a b => exact steps_conv (toSteps (lawK h (translate g a) (translate g b)))
  | s_rule a b c =>
    exact steps_conv (toSteps (lawS h (translate g a) (translate g b) (translate g c)))

theorem ident (h : Acts m g) (x : T n) :
    Conv (action g (translate g clI) x) x :=
  let j := translate g .k
  steps_conv ((toSteps (lawS h j j x)).trans (toSteps (lawK h x (action g j x))))

theorem comp (h : Acts m g) (f d x : T n) :
    Conv (action g (action g (action g (translate g clB) f) d) x)
      (action g f (action g d x)) := by
  let j := translate g .k
  let z := translate g .s
  have h₀ := steps_conv (toSteps (lawS h (action g j z) j f))
  have h₁ := advanceLeft g (steps_conv (toSteps (lawK h z f))) (action g j f)
  have h₂ := steps_conv (toSteps (lawS h (action g j f) d x))
  have h₃ := advanceLeft g (steps_conv (toSteps (lawK h f x))) (action g d x)
  exact (advanceLeft g (advanceLeft g (h₀.trans h₁) d) x).trans (h₂.trans h₃)

theorem num0 (h : Acts m g) (f x : T n) :
    Conv (action g (action g (translate g (numeral 0)) f) x) x :=
  (advanceLeft g (steps_conv (toSteps (lawK h (translate g clI) f))) x).trans (ident h x)

theorem num1 (h : Acts m g) (f x : T n) :
    Conv (action g (action g (translate g (numeral 1)) f) x) (action g f x) := by
  let z := translate g (numeral 0)
  have e := steps_conv (toSteps (lawS h (translate g clB) z f))
  exact (advanceLeft g e x).trans ((comp h f (action g z f) x).trans
    (congrAct g (.refl f) (num0 h f x)))

theorem success (h : Acts m g) (e : Eqv m (numeral 0)) :
    Conv (test T.ap k g m) k :=
  (steps_conv (observed h m)).trans <|
    (advanceLeft g (respect h (e.app_right .k)) k).trans (num0 h (translate g .k) k)

end FrontierResearch.SingleArbitrary1215

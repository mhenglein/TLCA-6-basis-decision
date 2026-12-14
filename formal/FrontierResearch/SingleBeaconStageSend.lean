import FrontierResearch.SingleBeaconStageChain

/-! Produce the control list internally. Grouping the next nine stages
in twos or threes removes every pending operand. -/
namespace FrontierResearch.SingleBeaconStageSend
open SingleTrace SingleStack SingleExtract
open SingleMachine (Eqv arg pure)
open SingleOrbitBase (eval plug left strip applyK)
open SingleStaged (pad)
open SingleShadowSquare (square)
open SingleShape (Block)
open SingleBeaconBase
local notation "K" => Raw.k
local notation "U" => Raw.u

variable {r : Block} {q x y z L Lr : Raw} {i j n t : Nat}
open SingleBeaconStageChain (inputs descend)

def send : List Raw → Raw → Raw
  | [], b => b
  | f::l, b => W f (send l b)

/-- Each forwarded input is retained after the value of the following stages. -/
def output : List Raw → Raw → Raw → Raw
  | [], b, x => b ⋄ x
  | f::l, b, x => output l b (f ⋄ x) ⋄ x

theorem sent (r : Block) (l : List Raw) (b x : Raw) :
    E r (send l b ⋄ x) (output l b x) := by
  induction l generalizing x with
  | nil => exact .refl _
  | cons f l ih => exact (call r f (send l b) x).trans (left (ih _) x)

def stages (t : Nat) (L : Raw) := List.replicate t K ++ [U,K,K,U ⋄ L]
def G (t : Nat) (L : Raw) := send (stages t L) pick

theorem deliver (r : Block) (L Lr : Raw) (d : t=3 ∨ t=4) :
    E r (G t L ⋄ cargo Lr)
      (stack (pick ⋄ seed L Lr t) (inputs (cargo Lr) t (t+3))) := by
  have a := sent r (stages t L) pick (cargo Lr)
  rcases d with rfl|rfl <;> exact a

theorem clean (d : t=3 ∨ t=4) (a : pure L) : pure (G t L) := by
  rcases d with rfl|rfl <;>
    simp [G,stages,List.replicate,send,pick,W,pad,SingleMachine.pure,a]

theorem resolve (h : E r (eval r q) (K ⋄ x)) : E r (pick ⋄ q) x := by
  apply (fire r K (K ⋄ K) q).trans
  apply (left (left (left (applyK _ _ _) _) _) _).trans
  exact (left (applyK _ _ _) _).trans (strip h _)

def Return (r : Block) (t : Nat) (L Lr : Raw) :=
  E r (eval r (seed L Lr t)) (K ⋄ state (seed L Lr t) (t+3))

theorem clearInputs (a : Table r t L Lr) (d : t=3 ∨ t=4) (h : Return r t L Lr) :
    E r (G t L ⋄ cargo Lr) (pad (t-1) (cargo Lr)) :=
  (deliver r L Lr d).trans
    ((SingleVisible.lift (resolve h) (inputs (cargo Lr) t (t+3))).trans
      (descend a (Nat.le_refl _)))

theorem cleanW (a : pure x) (b : pure y) : pure (W x y) := by
  simp [W,pad,SingleMachine.pure,a,b]

def Reaches (r : Block) (z y : Raw) := ∃ p, pure p ∧ E r (p ⋄ z) y

variable {f g eraser : Raw}

theorem two (o : pure eraser) (e : E r (eraser ⋄ y) (pad 2 y)) (a : pure f)
    (p : Reaches r (f ⋄ z) y) : Reaches r z y := by
  obtain ⟨p,op,v⟩ := p
  refine ⟨W f (W p eraser),cleanW a (cleanW op o),?_⟩
  apply (call _ _ _ _).trans
  apply (left (call _ _ _ _) _).trans
  exact strip (strip ((arg _ v).trans e) _) _

theorem three (o : pure eraser) (e : E r (eraser ⋄ y) (pad 3 y)) (a : pure f) (b : pure g)
    (p : Reaches r (g ⋄ (f ⋄ z)) y) : Reaches r z y := by
  obtain ⟨p,op,v⟩ := p
  refine ⟨W f (W g (W p eraser)),cleanW a (cleanW b (cleanW op o)),?_⟩
  apply (call _ _ _ _).trans
  apply (left (call _ _ _ _) _).trans
  apply (left (left (call _ _ _ _) _) _).trans
  exact strip (strip (strip ((arg _ v).trans e) _) _) _

/-- The final U Lr has input K(K(U([5]F))). The preceding eight
stages are five copies of K followed by U, K and K. -/
theorem nine (a : Table r t L Lr) (d : t=3 ∨ t=4) (h : Return r t L Lr) :
    Reaches r F (cargo Lr) := by
  have o := clean d a.cleanL
  have e := clearInputs a d h
  have finish : Reaches r (pad 2 (U ⋄ pad 5 F)) (cargo Lr) :=
    ⟨U ⋄ Lr,a.cleanR,.refl _⟩
  rcases d with rfl|rfl
  · have k {x : Raw} : Reaches r (K ⋄ x) (cargo Lr) → Reaches r x (cargo Lr) :=
      two o e rfl
    exact k (k (k (k (k (two o e (f:=U) rfl (k (k finish)))))))
  have kk {x : Raw} : Reaches r (K ⋄ (K ⋄ x)) (cargo Lr) → Reaches r x (cargo Lr) :=
    three o e rfl rfl
  exact kk (kk (three o e (f:=K) (g:=U) rfl rfl (kk finish)))

end FrontierResearch.SingleBeaconStageSend

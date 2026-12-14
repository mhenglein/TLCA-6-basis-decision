import FrontierResearch.SingleSignalCode

/-! Evaluate a candidate second leading block against seven commands.
Unknown records no equation and can still be discarded by K. -/
namespace FrontierResearch.SingleSignalEval
open SingleTrace
open SingleOrbitBase (eval plug strip)
open SingleStaged (pad)
open SingleShape (Block)
open SingleBeaconBase (E state)
open SingleBeaconStageChain (layers lastSlot previous)
open SingleSignalCode (Cmd Code Coded op action)

inductive Tag
  | unknown
  | value (i : Nat)
  | guard (i : Nat)
  | padded (m : Nat) (up : Bool)
  deriving Repr

/-- H applied to a state advances it, K protects it for one operand. -/
def applyOp (up : Bool) (j : Nat) : Tag :=
  if up then .value (j+1) else .guard j

/-- After q acts on state j, state i contributes another 3i operands.
The final two can retrieve the argument or the preceding state. -/
def response (i j : Nat) : Cmd → Tag
  | .use up => if i=0 then applyOp up j else .unknown
  | .give m up =>
    if 3*i ≤ m then .padded (m-3*i) up
    else if m+1=3*i then applyOp up j
    else if m+2=3*i ∧ up=false then .value (i-1)
    else .unknown

/-- Only direct table lookups are restricted to the seven indices. -/
def combine (f : Code) : Tag → Tag → Tag
  | .guard i, _ => .value i
  | .padded (m+1) up, _ => .padded m up
  | .padded 0 up, .value j => applyOp up j
  | .padded 0 false, .padded m up => .padded (m+1) up
  | .value i, .value j => if j ≤ 6 then response i j (f j) else .unknown
  | _, _ => .unknown

def compute (f : Code) : Block → Tag
  | .leaf _ => .value 0
  | .fork x y => combine f (compute f x) (compute f y)

def accepts (r : Block) (f : Code) : Bool :=
  match compute f r with
  | .guard i => decide (i=6)
  | _ => false

def Means (r : Block) (q x : Raw) : Tag → Prop
  | .unknown => True
  | .value i => E r x (state q i)
  | .guard i => E r x (.k ⋄ state q i)
  | .padded m up => E r x (pad m (op up))

variable {r : Block} {q x y : Raw} {i j : Nat} {up : Bool} {f : Code} {a b : Tag}

theorem carry (e : E r x y) (g : Means r q y a) : Means r q x a := by
  cases a with
  | unknown => trivial
  | value | guard | padded => exact e.trans g

theorem applyOp_sound (e : E r x (op up ⋄ state q j)) :
    Means r q x (applyOp up j) := by
  cases up <;> exact e

theorem response_sound {cmd : Cmd} (e : E r (q ⋄ state q j) (action (state q j) cmd)) :
    Means r q (state q i ⋄ state q j) (response i j cmd) := by
  cases cmd with
  | use up =>
    rw [response]
    split
    · subst i
      exact applyOp_sound e
    trivial
  | give m up =>
    rw [action] at e
    rw [response]
    split
    · exact layers i (m-3*i) (by rw [show 3*i+(m-3*i)=m by omega]; exact e)
    split
    · cases i with
      | zero => exfalso; omega
      | succ i =>
        rw [show m=3*(i+1)-1 by omega] at e
        exact applyOp_sound (lastSlot i e)
    split
    · rename_i h
      obtain ⟨_,rfl⟩ := h
      cases i with
      | zero => exfalso; omega
      | succ i =>
        rw [show m=3*(i+1)-2 by omega] at e
        exact previous i e
    trivial

theorem combine_sound (c : Coded r q f) (l : Means r q x a) (d : Means r q y b) :
    Means r q (x ⋄ y) (combine f a b) := by
  cases a with
  | unknown => trivial
  | guard i => exact strip l y
  | value i =>
    cases b with
    | value j =>
      rw [combine]
      split
      · exact carry (plug l d) (response_sound (i:=i) (c j (by assumption)))
      trivial
    | _ => trivial
  | padded n up =>
    cases n with
    | succ m => exact strip l y
    | zero =>
      cases b with
      | value j => exact applyOp_sound (plug l d)
      | padded m v =>
        cases up with
        | false => exact plug l d
        | true => trivial
      | _ => cases up <;> trivial

theorem compute_sound (c : Coded r q f) (w : Block) :
    Means r q (eval w q) (compute f w) := by
  induction w with
  | leaf => exact Conv.refl _
  | fork _ _ l d => exact combine_sound c l d

theorem sound (c : Coded r q f) (a : accepts r f) : E r (eval r q) (Raw.k ⋄ state q 6) := by
  have d := compute_sound c r
  unfold accepts at a
  split at a
  · rename_i i h
    have eq := of_decide_eq_true a
    subst i
    rw [h] at d
    exact d
  contradiction

end FrontierResearch.SingleSignalEval

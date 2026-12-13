import FrontierResearch.Binary

/-! Direct simulation of deterministic one-tape Turing machines in SK.
There is no time bound. Each transition reads the scanned symbol and
either halts with a bit or writes a symbol and moves by one cell. -/
namespace FrontierResearch.Turing
open Diagonal Bracket Bracket.E

inductive Action (n a : Nat) where
  | halt (b : Bool)
  | left (q : V n) (w : V a)
  | right (q : V n) (w : V a)

structure TM (n a : Nat) where
  start : V n
  blank : V a
  digit : Bool → V a
  step : V n → V a → Action n a

/-- Each list begins at the nearest cell. The scanned cell belongs to
the right list. Empty lists continue with blanks in either direction. -/
def top (b : V a) (xs : List (V a)) := xs.headD b

inductive Halts (M : TM n a) : V n → List (V a) → List (V a) → Bool → Prop where
  | stop {q l r b} : M.step q (top M.blank r) = .halt b → Halts M q l r b
  | right {q l r q' w b} : M.step q (top M.blank r) = .right q' w →
      Halts M q' (w :: l) r.tail b → Halts M q l r b
  | left {q l r q' w b} : M.step q (top M.blank r) = .left q' w →
      Halts M q' l.tail (top M.blank l :: w :: r.tail) b → Halts M q l r b

def Runs (M : TM n a) (xs : List Bool) (b : Bool) :=
  Halts M M.start [] (xs.map M.digit) b

def Correct (M : TM n a) (B : List Rule) :=
  ∃ b, Runs M (Binary.inputBits B) b ∧ (b = true ↔ Complete B)

def Decides (M : TM n a) := ∀ B, Correct M B

/-- Scott codes for finite indices. -/
def next := fn3 (v 0 ⊚ v 2)

def tag : {n : Nat} → V n → CL
  | 0, i => Empty.elim i
  | _+1, none => .k
  | _+1, some i => next ⋄ tag i

def table : {n : Nat} → (V n → CL) → CL
  | 0, _ => .k
  | _+1, f => fn1 (v 0 ⊚ lit (f none) ⊚ lit (table (fun i => f (some i))))

theorem fetch (f : V n → CL) (i : V n) : Eqv (table f ⋄ tag i) (f i) := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    let rest := fun j : V n => f (some j)
    have p : Eqv (table f ⋄ tag i) (tag i ⋄ f none ⋄ table rest) :=
      beta1 (v 0 ⊚ lit (f none) ⊚ lit (table rest)) (tag i)
    cases i with
    | none => exact p.trans (Eqv.k_rule _ _)
    | some j =>
      have q : Eqv (tag (n := n+1) (some j) ⋄ f none ⋄ table rest)
          (table rest ⋄ tag j) := beta3 (v 0 ⊚ v 2) (tag j) (f none) (table rest)
      exact p.trans (q.trans (ih rest j))

/-- Scott lists support an empty case and a case taking a symbol and tail. -/
def cell := fn4 (v 0 ⊚ v 3 ⊚ v 2)

def stack : List (V a) → CL
  | [] => .k
  | x :: xs => cell ⋄ tag x ⋄ stack xs

def pop (b : V a) (s h : E n) := s ⊚ (h ⊚ lit (tag b) ⊚ lit .k) ⊚ h

theorem take_cell (b : V a) (xs : List (V a)) (h : CL) :
    Eqv (stack xs ⋄ (h ⋄ tag b ⋄ .k) ⋄ h) (h ⋄ tag (top b xs) ⋄ stack xs.tail) := by
  cases xs with
  | nil => exact Eqv.k_rule _ _
  | cons x xs => exact beta4 (v 0 ⊚ v 3 ⊚ v 2) (tag x) (stack xs) (h ⋄ tag b ⋄ .k) h

def digitCode (M : TM n a) (b : Bool) := cell ⋄ tag (M.digit b)

theorem start_stack (M : TM n a) (xs : List Bool) :
    Binary.tape (digitCode M) .k xs = stack (xs.map M.digit) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change cell ⋄ tag (M.digit x) ⋄ Binary.tape (digitCode M) .k xs = _
    rw [ih]
    rfl

def result (b : Bool) := numeral (if b then 1 else 0)

/-- The left move takes the previous left symbol and pushes it before
the just-written cell on the right. Arguments are the recursive call,
right tail, symbol on the left and left tail, in that order. -/
def goLeft (q : V n) (w : V a) : E 4 :=
  v 3 ⊚ lit (tag q) ⊚ v 0 ⊚ (lit cell ⊚ v 1 ⊚ (lit cell ⊚ lit (tag w) ⊚ v 2))

def goRight (q : V n) (w : V a) : E 3 :=
  v 2 ⊚ lit (tag q) ⊚ (lit cell ⊚ lit (tag w) ⊚ v 1) ⊚ v 0

/-- An instruction expects the recursive call, left stack and right tail. -/
def instr (b : V a) : Action n a → CL
  | .halt bit => fn3 (lit (result bit))
  | .right q w => fn3 (goRight q w)
  | .left q w => fn3 (pop b (v 1) (lit (fn4 (goLeft q w)) ⊚ v 2 ⊚ v 0))

theorem move_left (b : V a) (q : V n) (w : V a) (f : CL) (l r : List (V a)) :
    Eqv (instr b (.left q w) ⋄ f ⋄ stack l ⋄ stack r)
      (f ⋄ tag q ⋄ stack l.tail ⋄ stack (top b l :: w :: r)) := by
  let h := fn4 (goLeft q w) ⋄ f ⋄ stack r
  have p : Eqv (instr b (.left q w) ⋄ f ⋄ stack l ⋄ stack r)
      (stack l ⋄ (h ⋄ tag b ⋄ .k) ⋄ h) :=
    beta3 (pop b (v 1) (lit (fn4 (goLeft q w)) ⊚ v 2 ⊚ v 0)) f (stack l) (stack r)
  exact (p.trans (take_cell b l h)).trans
    (beta4 (goLeft q w) f (stack r) (tag (top b l)) (stack l.tail))

def control (M : TM n a) :=
  table (fun q => table (fun x => instr M.blank (M.step q x)))

theorem lookup (M : TM n a) (q : V n) (x : V a) :
    Eqv (control M ⋄ tag q ⋄ tag x) (instr M.blank (M.step q x)) :=
  ((fetch (fun j => table (fun y => instr M.blank (M.step j y))) q).app_right
    (tag x)).trans (fetch (fun y => instr M.blank (M.step q y)) x)

/-- Arguments are the recursive call, state, left stack, scanned symbol
and right tail. -/
def branch (M : TM n a) : E 5 :=
  lit (control M) ⊚ v 3 ⊚ v 1 ⊚ v 4 ⊚ v 2 ⊚ v 0

def action (M : TM n a) : E 4 :=
  pop M.blank (v 0) (lit (fn5 (branch M)) ⊚ v 3 ⊚ v 2 ⊚ v 1)

def half (f : CL) := fn1 (lit f ⊚ (v 0 ⊚ v 0))
def fix (f : CL) := half f ⋄ half f

theorem unfold_fix (f : CL) : Eqv (fix f) (f ⋄ fix f) :=
  beta1 (lit f ⊚ (v 0 ⊚ v 0)) (half f)

def loop (M : TM n a) := fix (fn4 (action M))

theorem execute (M : TM n a) (q : V n) (l r : List (V a)) :
    Eqv (loop M ⋄ tag q ⋄ stack l ⋄ stack r)
      (instr M.blank (M.step q (top M.blank r)) ⋄ loop M ⋄ stack l ⋄ stack r.tail) := by
  let h := fn5 (branch M) ⋄ loop M ⋄ tag q ⋄ stack l
  let x := tag (top M.blank r)
  let tail := stack r.tail
  have p : Eqv (loop M ⋄ tag q ⋄ stack l ⋄ stack r)
      (stack r ⋄ (h ⋄ tag M.blank ⋄ .k) ⋄ h) :=
    ((unfold_fix (fn4 (action M))).app3 _ _ _).trans
      (beta4 (action M) (loop M) (tag q) (stack l) (stack r))
  have e : Eqv (h ⋄ x ⋄ tail) (control M ⋄ tag q ⋄ x ⋄ loop M ⋄ stack l ⋄ tail) :=
    beta5 (branch M) (loop M) (tag q) (stack l) x tail
  exact ((p.trans (take_cell M.blank r h)).trans e).trans
    ((lookup M q (top M.blank r)).app3 _ _ _)

theorem simulate {M : TM n a} {q l r b} (run : Halts M q l r b) :
    Eqv (loop M ⋄ tag q ⋄ stack l ⋄ stack r) (result b) := by
  induction run with
  | @stop q l r b eq =>
    have p := execute M q l r
    rw [eq] at p
    exact p.trans (beta3 (lit (result b)) (loop M) (stack l) (stack r.tail))
  | @right q l r q' w b eq _ ih =>
    have p := execute M q l r
    rw [eq] at p
    exact p.trans ((beta3 (goRight q' w) (loop M) (stack l) (stack r.tail)).trans ih)
  | @left q l r q' w b eq _ ih =>
    have p := execute M q l r
    rw [eq] at p
    exact p.trans ((move_left M.blank q' w (loop M) l r.tail).trans ih)

def driver (M : TM n a) := loop M ⋄ tag M.start ⋄ .k

theorem computes {M : TM n a} {xs b} (h : Runs M xs b) :
    Eqv (driver M ⋄ Binary.tape (digitCode M) .k xs) (result b) := by
  rw [start_stack]
  exact simulate h

/-- The machine is required to halt correctly on the displayed family
only. No condition is needed on malformed inputs or any other lists. -/
theorem obstruction (M : TM n a) (ok : ∀ m, Correct M (Verdict.input m)) : False := by
  apply Binary.impossible (digitCode M) .k (driver M)
  · intro m hm
    obtain ⟨b,h,eq⟩ := ok m
    obtain rfl := eq.mpr hm
    exact computes h
  · intro m hm
    obtain ⟨b,h,eq⟩ := ok m
    cases b with
    | true => exact (hm (eq.mp rfl)).elim
    | false => exact computes h

theorem restricted (M : TM n a)
    (ok : ∀ B : List Rule, B.Nodup → B.length = 13 →
      (∀ u ∈ B, u.arity ≤ 15) → Correct M B) : False :=
  obstruction M (fun m => ok _ (Binary.distinct m) (Verdict.size m) (fun _ => Verdict.arity))

/-- No finite program on a two-way infinite tape decides the original
finite proper basis problem. -/
theorem undecidable : ¬ ∃ n a, ∃ M : TM n a, Decides M := by
  rintro ⟨n,a,M,h⟩
  exact obstruction M (fun m => h (Verdict.input m))

/- A control travels to the blank left of the input, returns, and reads
the first bit. It accepts every nonempty list and rejects the empty one. -/
def zero : V 3 := none
def one : V 3 := some none
def gap : V 3 := some (some none)
def encodeBit (b : Bool) := if b then one else zero

def bounce : TM 3 3 where
  start := zero
  blank := gap
  digit := encodeBit
  step q x := match q with
    | none => .left one x
    | some none => .right gap x
    | some (some _) => .halt (match x with | some none => true | _ => false)

theorem first_bit (b : Bool) (xs : List Bool) : Runs bounce (b :: xs) b := by
  apply Halts.left (q' := one) (w := encodeBit b) rfl
  apply Halts.right (q' := gap) (w := gap) rfl
  cases b <;> exact .stop rfl

theorem empty_control : Correct bounce [] :=
  ⟨false, first_bit false [], ⟨fun h => by contradiction, fun h => (empty_incomplete h).elim⟩⟩

theorem sk_control : Correct bounce [S,K] :=
  ⟨true, first_bit true _, ⟨fun _ => sk_complete, fun _ => rfl⟩⟩

end FrontierResearch.Turing

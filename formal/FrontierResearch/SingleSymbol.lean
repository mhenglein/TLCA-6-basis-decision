import FrontierResearch.SingleReuse

/-! A finite positive test for trailing trees. Each unknown operand is independent. -/
namespace FrontierResearch.SingleSymbol
open T SingleWire SingleLength SingleRear SingleFactor
open SingleSeries (pad)

open SingleShape (Block dot)
open SingleRetract (eval)
open SingleReuse (Returns)
open LastBlock (basis)

/-- Partial information about a term. A separate unknown may represent
an arbitrary expression at every occurrence. -/
inductive Val where
  | any
  | constK
  | mark
  | hold : Val → Val

open Val
variable {r : Block} {w : Nat} {y p q : T 1} {a b : Val}

def fits (t : T 1) : Val → T 1 → Prop
  | any, _ => True
  | constK, p => Conv p k
  | mark, p => Conv p t
  | hold a, p => ∃ z, Conv p (k ⬝ z) ∧ fits t a z

variable {t : T 1}

theorem earlier (h : fits t a q) (e : Conv p q) : fits t a p := by
  cases a with
  | any => trivial
  | constK | mark => exact e.trans h
  | hold _ =>
    obtain ⟨z,u,v⟩ := h
    exact ⟨z,e.trans u,v⟩

def drop : Val → Val
  | hold v => v
  | constK => hold any
  | _ => any

theorem discard (h : fits t a p) (x : T 1) : fits t (drop a) (p ⬝ x) := by
  cases a with
  | any | mark => trivial
  | constK => exact ⟨x,push h _,trivial⟩
  | hold _ =>
    obtain ⟨z,u,v⟩ := h
    exact earlier v ((push u _).trans (k_two _ _))

def skip : Nat → Val → Val
  | 0, a => a
  | n+1, a => drop (skip n a)

theorem forget (h : fits t a p) (m : Added p n q) : fits t (skip n a) q := by
  induction m with
  | same e => exact earlier h e
  | push _ e ih => exact earlier (discard ih _) e

def tower : Nat → Val
  | 0 => constK
  | n+1 => hold (tower n)

theorem fitA (t : T 1) (w : Nat) : fits t (tower w) (A w) := by
  induction w with
  | zero => exact Conv.refl _
  | succ w ih => exact ⟨_,Conv.refl _,ih⟩

def diagonal : Nat → Val
  | 0 => hold constK
  | w+1 => tower w

theorem twice (t : T 1) (w : Nat) : fits t (diagonal w) (A w ⬝ A w) := by
  cases w with
  | zero => exact ⟨_,Conv.refl _,Conv.refl _⟩
  | succ w => exact earlier (fitA _ _) (k_two _ _)

def step (w : Nat) : Val → Val → Val
  | any, _ => any
  | constK, v => hold v
  | hold v, _ => v
  | mark, any => any
  | mark, constK => skip 4 (hold (tower w))
  | mark, hold v => skip 4 v
  | mark, mark => skip 8 (diagonal w)

local notation "T₀" => store r w y

theorem fire (h : fits T₀ b q) : fits T₀ (step w mark b) (T₀ ⬝ q) := by
  cases b with
  | any => trivial
  | constK =>
    have u : fits T₀ (hold (tower w)) (q ⬝ A w) :=
      ⟨_,push h _,fitA _ _⟩
    exact forget u (five _ _ _ _)
  | hold v => exact forget (discard h _) (five _ _ _ _)
  | mark =>
    have u := SingleTail.shift (push h (A w)) (five r w y q)
    exact forget (twice _ _) (merge (five _ _ _ _) u)

theorem applyVal (h : fits T₀ a p) (j : fits T₀ b q) :
    fits T₀ (step w a b) (p ⬝ q) := by
  cases a with
  | any => trivial
  | constK => exact ⟨_,push h _,j⟩
  | hold _ => exact discard h _
  | mark => exact earlier (fire j) (push h _)

def value (w : Nat) : Block → Val
  | .leaf _ => mark
  | .fork l s => step w (value w l) (value w s)

theorem sound (r : Block) (w : Nat) (y : T 1) (l : Block) :
    fits (store r w y) (value w l) (eval (store r w y) l) := by
  induction l with
  | leaf => exact Conv.refl _
  | fork _ _ h j => exact applyVal h j

def height : Val → Option Nat
  | mark => some 0
  | hold v => (height v).map Nat.succ
  | _ => none

theorem readHeight (h : fits t a p) (e : height a = some n) : Conv p (pad n t) := by
  induction a generalizing p n with
  | any | constK => contradiction
  | mark =>
    simp only [height,Option.some.injEq] at e
    subst n
    exact h
  | hold a ih =>
    obtain ⟨z,f,g⟩ := h
    cases v : height a with
    | none => rw [height,v] at e; contradiction
    | some m =>
      simp only [height,v,Option.map_some,Option.some.injEq] at e
      subst n
      exact f.trans (arg k (ih g v))

def ok (r : Block) (w : Nat) : Bool :=
  match height (value w r) with
  | some (_+1) => true
  | _ => false

def test (r : Block) := (List.range (weight r)).any (ok r)

theorem certificate (h : ok r w) : ∃ j, Returns r w j := by
  unfold ok at h
  split at h
  · rename_i j e
    exact ⟨j,fun y => readHeight (sound r w y r) e⟩
  contradiction

theorem covers (h : test r) :
    Complete (basis (rule r)) ↔ SingleLeaf.chosen true r := by
  obtain ⟨w,_,e⟩ := List.any_eq_true.mp h
  obtain ⟨_,v⟩ := certificate e
  exact SingleReuse.criterion v

end FrontierResearch.SingleSymbol

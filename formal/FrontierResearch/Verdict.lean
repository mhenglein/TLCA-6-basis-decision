import FrontierResearch.Machine
import FrontierResearch.Amplify
import FrontierResearch.Numerals

/-! The effective family, its opposite answers and the diagonal.
The computation model is equational SK on combinatory Church numerals. -/
namespace FrontierResearch.Verdict
open T Tests Force Machine Diagonal Counts

/-- No constants are available inside a test other than its parameters. -/
def code : CL → Row
  | .k => codeK
  | .s => codeS
  | .ap f a => .fork (.fork (code f) (code a)) marker

def program (m : CL) : Row := .fork (.fork (code (.ap m .k)) hole) marker

def repeated (t : Row) := Amplify.seven (rows t)

/-- This expands the genuine application tree. The proof never needs
to materialize all the copies of its leaves. -/
def input (m : CL) : List Rule := Rules.basis (repeated (program m))

theorem size (m : CL) : (input m).length = 13 := Rules.thirteen _
theorem arity {m : CL} {u : Rule} (hu : u ∈ input m) : u.arity ≤ 15 := by
  rcases Rules.arities hu with h | h | h | h <;> omega

theorem occurrences (t a : Row) : a ∈ repeated t ↔ a ∈ rows t := by
  simp only [repeated, Amplify.seven, List.mem_flatMap, List.mem_replicate]
  constructor
  · rintro ⟨b,mem,_,rfl⟩
    exact mem
  · intro h
    exact ⟨_,h,by decide,rfl⟩

theorem blocks (t : Row) : Barrier leading (rest t) (repeated t) := by
  intro σ v path hd
  have p := Amplify.extract σ (rows t) path hd
  exact ⟨fun a mem => Cancel.steps_conv (p a mem).steps, Amplify.outer σ leading (rest t)⟩

theorem meaning (σ : Env) (m : CL) :
    run σ (code m) = eval (run σ codeK) (run σ codeS) (H σ) m := by
  induction m with
  | s | k => rfl
  | ap f a hf ha =>
    change run σ (code f) ⬝ run σ (code a) ⬝ H σ = _
    rw [hf, ha]
    rfl

theorem implement {σ : Env} (data : Data σ) (act : Act (wk (σ Tests.g))) :
    Laws (run σ codeK) (run σ codeS) (H σ) :=
  ⟨k_law data act, s_law data act⟩

theorem calculation (σ : Env) (m : CL) :
    Guard.test σ (program m) =
      eval (run σ codeK) (run σ codeS) (H σ) (.ap m .k) ⬝ z ⬝ H σ := by
  rw [← meaning]
  rfl

theorem zero {m : CL} (eq : Eqv m (numeral 0)) : Complete (input m) := by
  apply Rules.yes _ _ (occurrences (program m))
  rw [calculation]
  exact program_zero (implement literal_data literal_rule) eq

theorem one {m : CL} (eq : Eqv m (numeral 1)) : ¬ Complete (input m) := by
  intro complete
  obtain ⟨σ,data,act,ok⟩ :=
    Rules.recover _ _ (occurrences (program m)) (blocks (program m)) complete
  rw [calculation] at ok
  exact program_one_not (implement data act) eq ok

theorem separates : Separates (fun m => Complete (input m)) := ⟨zero,one⟩

theorem positive : Complete (input (numeral 0)) := zero (.refl _)
theorem negative : ¬ Complete (input (numeral 1)) := one (.refl _)

/-- One total enumeration of explicit finite proper inputs. -/
def family (e : Nat) : List Rule := input (.ap (decode e) (numeral e))

/-- The proposed algorithm returns one on complete sets and zero otherwise. -/
def Answers (d : Nat → Bool) : Prop :=
  ∀ e, d e = true ↔ Complete (family e)

def Computed (d : Nat → Bool) : Prop :=
  ∃ m : CL, ∀ e, Eqv (.ap m (numeral e)) (numeral (if d e then 1 else 0))

/-- No CL-computable characteristic function, even just on this family.
Classical numeral representability transfers this to recursive functions. -/
theorem undecidable : ¬ ∃ d : Nat → Bool, Computed d ∧ Answers d := by
  rintro ⟨d,⟨m,computes⟩,answers⟩
  apply no_representation separates encode_surjective m
  constructor
  · intro e yes
    have bit := (answers e).mpr yes
    have p := computes e
    rw [bit] at p
    exact p
  · intro e no
    have bit : d e = false := by
      cases h : d e with
      | false => rfl
      | true => exact (no ((answers e).mp h)).elim
    have p := computes e
    rw [bit] at p
    exact p

/-- The same conclusion for any choice of the composition combinator
in the standard numeral representation. -/
theorem any_composition {b : CL} (comp : Numerals.Composition b) (d : Nat → Bool)
    (answers : Answers d) (m : CL)
    (represented : ∀ e, Eqv (.ap m (Numerals.num b e))
      (Numerals.num b (if d e then 1 else 0))) : False :=
  undecidable ⟨d,⟨Numerals.transport b m,
    Numerals.transfer comp (fun e => if d e then 1 else 0) represented⟩,answers⟩

end FrontierResearch.Verdict

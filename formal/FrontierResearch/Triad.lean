import FrontierResearch.TriadSelect
import FrontierResearch.TriadRows
import FrontierResearch.TriadWriter

/-! Two fixed rules and one varying body. The machine sees ordinary bit
strings and is required to answer correctly only on the family below. -/
namespace FrontierResearch.Triad
open T Counts TriadRows TriadSelect Diagonal
open Machine (j₁ j₂ j₃ j₄ four send)
open TriadHead (Act)
open Force (Erases)

def R : Rule := ⟨5,body⟩

theorem shape : Consume.Heads body := rfl

theorem readback : Readback body := by
  intro σ law i τ
  match i with
  | none => exact read4 law (τ j₁) (τ j₂) (τ j₃) (τ j₄)
  | some none => exact read3 law (τ j₁) (τ j₂) (τ j₃) (τ j₄)
  | some (some none) => exact read2 law (τ j₁) (τ j₂) (τ j₃) (τ j₄)
  | some (some (some none)) => exact read1 law (τ j₁) (τ j₂) (τ j₃) (τ j₄)
  | some (some (some (some j))) => exact Empty.elim j

theorem head_ok : Conv (run (literal body) leading) z := by
  let τ := fun _ : V 4 => z ⬝ z
  let k := H (literal body)
  refine (literal_act body τ (Force.delay k 6)).trans ?_
  apply Tests.erase_all (literal_erase body) (n := 6)
  exact .snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil)))))

def pick (j : Nat) : Row := .fork gr (indexRow j)
def A : Row := .fork (pick 0) kr
def B : Row := pick 1
def D : Row := .fork (pick 2) kr
def E : Row := pick 3
def codeK : Row := .fork A D
def codeS : Row := .fork A (.fork B E)
def program := TriadWriter.program codeK codeS kr

def input := TriadWriter.input codeK codeS kr before [K,R]

theorem implement {σ : Env} (law : Erases (H σ)) (act : Act body (wk (σ g))) :
    Laws (run σ codeK) (run σ codeS) (H σ) := by
  let k := H σ
  have aLaw (c y : T 1) : Conv (run σ A ⬝ c ⬝ y ⬝ k) (c ⬝ y) :=
    (act (four k k c y) k).trans (op1 law k c y)
  constructor
  · intro u y
    have dLaw : Conv (run σ D ⬝ u ⬝ y ⬝ k) u :=
      (act (four (selector k 2) k u y) k).trans (op3 law k u y)
    exact (send (aLaw (run σ D) u) y k).trans dLaw
  · intro f r y
    have bLaw : Conv (run σ B ⬝ run σ E ⬝ f ⬝ r ⬝ k) (run σ E ⬝ f ⬝ r) :=
      (act (four (selector k 1) (run σ E) f r) k).trans (op2 law _ f r)
    have eLaw : Conv (run σ E ⬝ f ⬝ r ⬝ y ⬝ k)
        (f ⬝ y ⬝ k ⬝ (r ⬝ y ⬝ k) ⬝ k) :=
      (act (four (selector k 3) f r y) k).trans (op4 law f r y)
    have p := send (aLaw (run σ B ⬝ run σ E) f) r k
    exact (send (p.trans bLaw) y k).trans eLaw

theorem meaning (σ : Env) (m : CL) :
    run σ (TriadWriter.code codeK codeS kr m) =
    eval (run σ codeK) (run σ codeS) (H σ) m := by
  induction m with
  | s | k => rfl
  | ap f y hf hy =>
    change run σ (TriadWriter.code codeK codeS kr f) ⬝
      run σ (TriadWriter.code codeK codeS kr y) ⬝ H σ = _
    rw [hf,hy]
    rfl

theorem calculation (σ : Env) (m : CL) :
    run σ (program m) =
    eval (run σ codeK) (run σ codeS) (H σ) (.ap m .k) ⬝ z ⬝ H σ := by
  rw [← meaning]
  rfl

theorem zero {m : CL} (eq : Eqv m (numeral 0)) : Complete (input m) := by
  apply (TriadHead.guarded shape (rows (program m))).mpr
  apply genuine readback _ head_ok
  rw [calculation]
  exact program_zero (implement (literal_erase body) (literal_act body)) eq

theorem one {m : CL} (eq : Eqv m (numeral 1)) : ¬ Complete (input m) := by
  intro complete
  obtain ⟨σ,law,act,ok⟩ := recover shape readback (program m) complete
  rw [calculation] at ok
  exact program_one_not (implement law act) eq ok

theorem separates : Separates (fun m => Complete (input m)) := ⟨zero,one⟩
theorem positive : Complete (input (numeral 0)) := zero (.refl _)
theorem negative : ¬ Complete (input (numeral 1)) := one (.refl _)

def latest : Rule → Prop
  | ⟨0,_⟩ => False
  | ⟨_+1,b⟩ => Consume.Heads b

def J (m : CL) := Guard.rule (Amplify.seven (rows (program m)))

theorem fixed (m : CL) : input m = [J m,K,R] := rfl

theorem distinct (m : CL) : (input m).Nodup := by
  have diff : J m ≠ R := by
    intro eq
    have p : latest (J m) := eq.symm ▸ (show latest R from shape)
    change (some (some (some g)) : V 5) = none at p
    cases p
  have sizes : J m ≠ K := fun eq => (by decide : 5 ≠ 2) (congrArg Rule.arity eq)
  have rest : K ≠ R := fun eq => (by decide : 2 ≠ 5) (congrArg Rule.arity eq)
  simp only [fixed, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, sizes, diff, rest, not_false_eq_true, and_self]

theorem size (m : CL) : (input m).length = 3 := rfl

theorem arity {m : CL} {r : Rule} (mem : r ∈ input m) : r.arity ≤ 5 := by
  rw [fixed] at mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact Nat.le_refl 5
  rcases List.mem_cons.mp tail with rfl | last
  · exact (by decide : 2 ≤ 5)
  cases List.mem_singleton.mp last
  exact Nat.le_refl 5

theorem obstruction (M : Turing.TM n a) (ok : ∀ m, Turing.Correct M (input m)) : False :=
  TriadWriter.obstruction codeK codeS kr before [K,R] separates M ok

theorem restricted (M : Turing.TM n a)
    (ok : ∀ L : List Rule, L.Nodup → L.length = 3 →
      (∀ r ∈ L, r.arity ≤ 5) → Turing.Correct M L) : False :=
  obstruction M (fun m => ok _ (distinct m) (size m) (fun _ => arity))

end FrontierResearch.Triad

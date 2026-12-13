import FrontierResearch.Quotation
import FrontierResearch.Verdict

/-! A binary prefix notation. A number is n ones followed by zero.
A body is 0 index or 1 body body. A rule is arity body.
A list is 0 or 1 rule list. All variable indices count from the inside.
A word is kept as a concatenation tree until the final flattening. -/
namespace FrontierResearch.Binary
open Diagonal Bracket Bracket.E Quotation Tests

inductive Word where
  | bit (b : Bool)
  | cat (s t : Word)
open Word

def bits : Word → List Bool
  | bit b => [b]
  | cat s t => bits s ++ bits t

def unary : Nat → Word
  | 0 => bit false
  | n+1 => cat (bit true) (unary n)

def index : {n : Nat} → V n → Nat
  | 0, i => Empty.elim i
  | _+1, none => 0
  | _+1, some i => index i + 1

def variableWord (i : V n) := cat (bit false) (unary (index i))
def join (a b : Word) := cat (bit true) (cat a b)

def body (l : V n → Word) : Body n → Word
  | .leaf i => l i
  | .fork a b => join (body l a) (body l b)

def rule (r : Rule) := cat (unary r.arity) (body variableWord r.body)
def rules : List Rule → Word
  | [] => bit false
  | r :: rs => join (rule r) (rules rs)

def inputBits (rs : List Rule) := bits (rules rs)

/-- A difference list written with any chosen pair of bit constructors. -/
def write (pushBit : Bool → CL) : Word → CL
  | bit b => pushBit b
  | cat a b => clB ⋄ write pushBit a ⋄ write pushBit b

theorem write_bits (pushBit : Bool → CL) (w : Word) (tail : CL) :
    Eqv (write pushBit w ⋄ tail)
      ((bits w).foldr (fun b x => pushBit b ⋄ x) tail) := by
  induction w generalizing tail with
  | bit b => exact .refl _
  | cat a b ha hb =>
    rw [bits, List.foldr_append]
    exact (cl_b _ _ _).trans ((Eqv.ap (.refl _) (hb tail)).trans (ha _))

variable {p : Bool → CL}

def Prints (p : Bool → CL) (f : CL → Word) := Good (fun m => write p (f m))

theorem fixed (w : Word) : Prints p (fun _ => w) := constant _

theorem Prints.cat {f g} (hf : Prints p f) (hg : Prints p g) :
    Prints p (fun m => Word.cat (f m) (g m)) :=
  ((constant clB).ap hf).ap hg

theorem Prints.join {f g} (hf : Prints p f) (hg : Prints p g) :
    Prints p (fun m => Binary.join (f m) (g m)) :=
  (fixed (bit true)).cat (hf.cat hg)

/-- The leaf codes may themselves depend on the source tree. -/
def Builds (p : Bool → CL) (f : CL → Body n) :=
  ∀ l : V n → CL → Word, (∀ i, Prints p (l i)) →
    Prints p (fun m => body (fun i => l i m) (f m))

theorem tree_const (a : Body n) : Builds p (fun _ => a) := by
  intro l hl
  induction a with
  | leaf i => exact hl i
  | fork a b ha hb => exact ha.join hb

theorem Builds.fork {a b : CL → Body n} (ha : Builds p a) (hb : Builds p b) :
    Builds p (fun m => .fork (a m) (b m)) :=
  fun l hl => (ha l hl).join (hb l hl)

def fill (ρ : V n → V d) (u : Word) (l : V (d+1) → Word) : V (n+1) → Word
  | none => u
  | some i => l (some (ρ i))

theorem substitution (ρ : V n → V d) (a : Body (n+1)) (u : Body (d+1))
    (l : V (d+1) → Word) :
    body l (Guard.put ρ u a) = body (fill ρ (body l u) l) a := by
  induction a with
  | leaf i => cases i <;> rfl
  | fork _ _ ha hb => rw [Guard.put, body, ha, hb, body]

theorem Builds.put (ρ : V n → V d) {a : CL → Body (n+1)} {u : CL → Body (d+1)}
    (ha : Builds p a) (hu : Builds p u) :
    Builds p (fun m => Guard.put ρ (u m) (a m)) := by
  intro l hl
  simp only [substitution]
  apply ha (fun i m => fill ρ (body (fun j => l j m) (u m)) (fun j => l j m) i)
  intro i
  cases i with
  | none => exact hu l hl
  | some i => exact hl (some (ρ i))

theorem wraps (as : List (CL → Row)) (h : ∀ a ∈ as, Builds p a) :
    Builds p (fun m => Guard.layer (as.map (fun a => a m))) := by
  induction as with
  | nil => exact tree_const _
  | cons a as ih =>
    have first := h a (.head _)
    have rest := ih (fun b hb => h b (.tail _ hb))
    exact first.put Guard.old (rest.put id (first.put Guard.old (tree_const (n := 15) (.leaf none))))

def pairExpr (p : Bool → CL) (a b : E n) : E n :=
  lit clB ⊚ lit (p true) ⊚ (lit clB ⊚ a ⊚ b)

def combine (p : Bool → CL) : E 3 :=
  pairExpr p (pairExpr p (v 1) (v 0)) (v 2)

theorem fold_code (p : Bool → CL) (l : V 13 → Word) (m : CL) :
    Eqv (fold (write p (body l Machine.codeK)) (write p (body l Machine.codeS))
      (fn3 (combine p) ⋄ write p (body l Machine.marker)) m)
      (write p (body l (Verdict.code m))) := by
  induction m with
  | k | s => exact .refl _
  | ap f x hf hx =>
    let y := write p (body l Machine.marker)
    let a := write p (body l (Verdict.code f))
    let b := write p (body l (Verdict.code x))
    exact (Eqv.ap (.ap (.refl (fn3 (combine p) ⋄ y)) hf) hx).trans
      (beta3 (combine p) y a b)

theorem build_code : Builds p Verdict.code := by
  intro l hl
  have hk := tree_const Machine.codeK l hl
  have hs := tree_const Machine.codeS l hl
  have hm := tree_const Machine.marker l hl
  obtain ⟨d,h⟩ := recursor hk hs ((constant (fn3 (combine p))).ap hm)
  exact ⟨d, fun m => (h m).trans (fold_code p (fun i => l i m) m)⟩

theorem build_program : Builds p Verdict.program :=
  ((build_code.fork (tree_const Machine.codeK) |>.fork (tree_const Machine.marker)).fork
    (tree_const hole)).fork (tree_const Machine.marker)

def before : List Row :=
  leading :: projection eraser fst₂ ::
  ((all 4).map (fun i => projection (q i) i) ++
   (all 6).map (fun i => projection (r i) i) ++
   (all 5).map copy)

def tasks : List (CL → Row) :=
  (before.map (fun a _ => a) ++ [Verdict.program]).flatMap (fun f => List.replicate 7 f)

theorem task_rows (m : CL) :
    tasks.map (fun a => a m) = Verdict.repeated (Verdict.program m) := by
  have eq : rows (Verdict.program m) = before ++ [Verdict.program m] := by
    simp only [rows, rest, before, List.cons_append, List.append_assoc]
  rw [Verdict.repeated, eq]
  rw [tasks, List.map_flatMap]
  simp only [Amplify.seven, List.map_replicate, List.flatMap_append, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil]

theorem task_build (f : CL → Row) (h : f ∈ tasks) : Builds p f := by
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact tree_const b
  · obtain rfl := List.mem_singleton.mp h
    exact build_program

theorem writer (p : Bool → CL) : Prints p (fun m => rules (Verdict.input m)) := by
  have h : Builds p (fun m => Guard.layer (Verdict.repeated (Verdict.program m))) := by
    simp only [← task_rows]
    exact wraps tasks task_build
  have code := h (fun i _ => variableWord i) (fun i => fixed _)
  exact ((fixed (unary 15)).cat code).join (fixed (rules ((all 12).map literal)))

def tape (p : Bool → CL) (nil : CL) (bs : List Bool) :=
  bs.foldr (fun b x => p b ⋄ x) nil

theorem build_tape (p : Bool → CL) (nil : CL) :
    Good (fun m => tape p nil (inputBits (Verdict.input m))) := by
  obtain ⟨d,h⟩ := Good.ap (writer p) (constant nil)
  exact ⟨d, fun m => (h m).trans (write_bits p _ nil)⟩

/-- Even a classifier required to answer only on the thirteen-rule
inputs cannot read their binary encodings and return the correct bit. -/
theorem impossible (p : Bool → CL) (nil d : CL)
    (yes : ∀ m, Complete (Verdict.input m) →
      Eqv (d ⋄ tape p nil (inputBits (Verdict.input m))) (numeral 1))
    (no : ∀ m, ¬ Complete (Verdict.input m) →
      Eqv (d ⋄ tape p nil (inputBits (Verdict.input m))) (numeral 0)) : False :=
  diagonal Verdict.separates ((constant d).ap (build_tape p nil)) yes no

theorem index_injective (n : Nat) : Function.Injective (index (n := n)) := by
  induction n with
  | zero => intro i; exact Empty.elim i
  | succ n ih =>
    intro i j h
    cases i <;> cases j <;> simp only [index, Nat.succ.injEq, Nat.succ_ne_zero,
      Nat.zero_ne_add_one] at h
    all_goals first | contradiction | exact congrArg Option.some (ih h) | rfl

theorem unary_prefix {n m : Nat} {s t}
    (h : bits (unary n) ++ s = bits (unary m) ++ t) : n = m ∧ s = t := by
  induction n generalizing m with
  | zero => cases m <;> simp [unary, bits] at h ⊢ <;> exact h
  | succ n ih =>
    cases m with
    | zero => simp [unary, bits] at h
    | succ m =>
      simp only [unary, bits, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih h.2
      exact ⟨rfl,rfl⟩

theorem body_prefix {a b : Body n} {s t}
    (h : bits (body variableWord a) ++ s = bits (body variableWord b) ++ t) :
    a = b ∧ s = t := by
  induction a generalizing b s t with
  | leaf i =>
    cases b with
    | fork => simp [body, variableWord, join, bits] at h
    | leaf j =>
      simp [body, variableWord, bits] at h
      obtain ⟨he, rfl⟩ := unary_prefix h
      exact ⟨congrArg Body.leaf (index_injective n he),rfl⟩
  | fork l r ha hb =>
    cases b with
    | leaf => simp [body, variableWord, join, bits] at h
    | fork c d =>
      simp [body, join, bits] at h
      obtain ⟨rfl, e⟩ := ha h
      obtain ⟨rfl, rfl⟩ := hb e
      exact ⟨rfl,rfl⟩

theorem rule_prefix {a b : Rule} {s t}
    (h : bits (rule a) ++ s = bits (rule b) ++ t) : a = b ∧ s = t := by
  obtain ⟨n,a⟩ := a
  obtain ⟨m,b⟩ := b
  simp only [rule, bits, List.append_assoc] at h
  obtain ⟨rfl,hb⟩ := unary_prefix h
  obtain ⟨rfl,rfl⟩ := body_prefix hb
  exact ⟨rfl,rfl⟩

theorem list_prefix {a b : List Rule} {s t}
    (h : inputBits a ++ s = inputBits b ++ t) : a = b ∧ s = t := by
  induction a generalizing b with
  | nil => cases b <;> simp [inputBits, rules, join, bits] at h ⊢ <;> exact h
  | cons a as ih =>
    cases b with
    | nil => simp [inputBits, rules, join, bits] at h
    | cons b bs =>
      simp [inputBits, rules, join, bits] at h
      obtain ⟨rfl,hb⟩ := rule_prefix h
      obtain ⟨rfl,rfl⟩ := ih hb
      exact ⟨rfl,rfl⟩

theorem faithful : Function.Injective inputBits := by
  intro a b h
  exact (list_prefix (a := a) (b := b) (s := []) (t := []) (by rw [h])).1

theorem distinct (m : CL) : (Verdict.input m).Nodup := by
  let fixedRules := (all 12).map literal
  have tail : fixedRules.Nodup := by
    have codes : (fixedRules.map (fun r => bits (rule r))).Nodup := by decide
    exact List.Pairwise.of_map (S := Ne) (fun r => bits (rule r))
      (fun _ _ h eq => h (congrArg (fun r => bits (rule r)) eq)) codes
  apply List.nodup_cons.mpr
  refine ⟨?_,tail⟩
  intro h
  have sizes : (fixedRules.map Rule.arity) = [6,2,6,6,6,6,6,6,4,4,4,4] := rfl
  have bad : 15 ∈ fixedRules.map Rule.arity := List.mem_map_of_mem (f := Rule.arity) h
  rw [sizes] at bad
  exact (by decide : 15 ∉ ([6,2,6,6,6,6,6,6,4,4,4,4] : List Nat)) bad

end FrontierResearch.Binary

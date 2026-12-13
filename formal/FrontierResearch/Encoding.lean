import FrontierResearch.Guard

/-! The concrete four-rule reduction. The oldest parameter is E.
Each new index adds its own adjacent pair of parameters F and G. -/
namespace FrontierResearch.Encoding
open T Counts Guard

def slots : Nat → Nat
  | 0 => 1
  | n+1 => slots n + 2

def er : (n : Nat) → V (slots n)
  | 0 => none
  | n+1 => some (some (er n))

def left : {n : Nat} → V n → V (slots n)
  | 0, i => Empty.elim i
  | _+1, none => some none
  | _+1, some i => some (some (left i))

def right : {n : Nat} → V n → V (slots n)
  | 0, i => Empty.elim i
  | _+1, none => none
  | _+1, some i => some (some (right i))

def pack (e : T 0) : {n : Nat} → (V n → T 0) → (V n → T 0) → V (slots n) → T 0
  | 0, _, _, _ => e
  | _+1, _, g, none => g none
  | _+1, f, _, some none => f none
  | _+1, f, g, some (some i) => pack e (fun j => f (some j)) (fun j => g (some j)) i

theorem pack_er (e : T 0) (f g : V n → T 0) : pack e f g (er n) = e := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (fun i => f (some i)) (fun i => g (some i))

theorem pack_left (e : T 0) (f g : V n → T 0) (i : V n) : pack e f g (left i) = f i := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    cases i with
    | none => rfl
    | some i => exact ih (fun j => f (some j)) (fun j => g (some j)) i

theorem pack_right (e : T 0) (f g : V n → T 0) (i : V n) : pack e f g (right i) = g i := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    cases i with
    | none => rfl
    | some i => exact ih (fun j => f (some j)) (fun j => g (some j)) i

theorem pack_ok {e : T 0} {f g : V n → T 0} (he : Built fixed e)
    (hfg : ∀ i, Built fixed (f i) ∧ Built fixed (g i)) (i : V (slots n)) :
    Built fixed (pack e f g i) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    cases i with
    | none => exact (hfg none).2
    | some i =>
      cases i with
      | none => exact (hfg none).1
      | some i =>
        exact ih (f := fun j => f (some j)) (g := fun j => g (some j))
          (fun j => hfg (some j)) i

def allNames : (n : Nat) → List (V n)
  | 0 => []
  | n+1 => none :: (allNames n).map some

theorem listed (i : V n) : i ∈ allNames n := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    cases i with
    | none => exact .head _
    | some i => exact .tail _ (List.mem_map_of_mem (ih i))

abbrev Row (n : Nat) := Body (slots n + 1)
def hole (n : Nat) : Row n := .leaf none
def slot (i : V (slots n)) : Row n := .leaf (some i)

def project (n : Nat) : Row n :=
  .fork (.fork (slot (er n)) (hole n)) (.fork (hole n) (hole n))

def undo (i : V n) : Row n :=
  .fork (slot (left i)) (.fork (slot (right i)) (hole n))

def clause : List (V n) → Row n
  | [] => .fork (slot (er n)) (hole n)
  | i :: xs => .fork (slot (left i)) (clause xs)

def rows (sets : List (List (V n))) : List (Row n) :=
  project n :: ((allNames n).map undo ++ sets.map clause)

def basis (sets : List (List (V n))) := input (rows sets)

theorem clause_test (σ : V (slots n) → T 0) (xs : List (V n)) :
    test σ (clause xs) = chain (fun i => σ (left i)) xs (wk (σ (er n)) ⬝ z) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change wk (σ (left i)) ⬝ test σ (clause xs) = wk (σ (left i)) ⬝ _
    rw [ih]
    rfl

theorem decode {sets : List (List (V n))} (sat : Solves B (rows sets)) :
    Tests (Built B) sets := by
  obtain ⟨σ,args,ok⟩ := sat
  refine ⟨σ (er n),fun i => σ (left i),fun i => σ (right i),args _,
    fun _ => ⟨args _,args _⟩,ok _ (.head _),?_,?_⟩
  · intro i
    exact ok (undo i) (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (listed i))))
  · intro xs mem
    rw [← clause_test]
    exact ok (clause xs) (.tail _ (List.mem_append_right _ (List.mem_map_of_mem mem)))

theorem include_fixed {t} (h : Built fixed t) (as : List (Body (n+1))) :
    Built (input as) t := by
  induction h with
  | atom mem => exact .atom (.tail _ mem)
  | ap _ _ f a => exact .ap f a

theorem encode {sets : List (List (V n))} (sat : Tests (Built fixed) sets) :
    Solves (basis sets) (rows sets) := by
  obtain ⟨e,f,g,he,hfg,proj,inv,clauses⟩ := sat
  let σ := pack e f g
  refine ⟨σ,fun i => include_fixed (pack_ok he hfg i) _,?_⟩
  intro a mem
  cases mem with
  | head =>
    change Conv (wk (pack e f g (er n)) ⬝ z ⬝ (z ⬝ z)) z
    rw [pack_er]
    exact proj
  | tail _ others =>
    rcases List.mem_append.mp others with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      change Conv (wk (pack e f g (left i)) ⬝ (wk (pack e f g (right i)) ⬝ z)) z
      rw [pack_left,pack_right]
      exact inv i
    · obtain ⟨xs,mem,rfl⟩ := List.mem_map.mp h
      rw [clause_test]
      have eq : (fun i : V n => σ (left i)) = f := funext (pack_left e f g)
      rw [eq, show σ (er n) = e from pack_er e f g]
      exact clauses xs mem

/-- Closed β-completeness of the four explicit proper rules is equivalent
to having sum one on every input list, counting repeated entries. -/
theorem reduction (sets : List (List (V n))) : Complete (basis sets) ↔ Sums sets := by
  constructor
  · intro h
    exact read_tests (decode ((four_iff (rows sets)).mp h))
  · intro h
    exact (four_iff _).mpr (encode (write_tests h))

theorem empty_collection : Complete (basis ([] : List (List (V 0)))) :=
  (reduction _).mpr ⟨Empty.elim, fun _ h => by cases h⟩

theorem empty_member : ¬ Complete (basis ([[]] : List (List (V 0)))) := by
  intro h
  exact empty_clause _ (write_tests ((reduction _).mp h))

theorem singleton_member : Complete (basis ([[none]] : List (List (V 1)))) :=
  (reduction _).mpr (read_tests single_clause)

theorem repeated_member : ¬ Complete (basis ([[none, none]] : List (List (V 1)))) := by
  intro h
  obtain ⟨k,hk⟩ := (reduction _).mp h
  have bad := hk [none,none] (.head _)
  change k none + (k none + 0) = 1 at bad
  omega

/-- Count leaves, giving the hole weight w. With w = 1 every leaf costs one. -/
def cost (w : Nat) : Body (m+1) → Nat
  | .leaf none => w
  | .leaf (some _) => 1
  | .fork a b => cost w a + cost w b

theorem cost_put (w : Nat) (ρ : V n → V m) (u : Body (m+1)) (a : Body (n+1)) :
    cost w (put ρ u a) = cost (cost w u) a := by
  induction a with
  | leaf i => cases i <;> rfl
  | fork _ _ f g => rw [put, cost, f, g, cost]

theorem cost_cons (a : Body (m+1)) (as : List (Body (m+1))) (w : Nat) :
    cost w (layer (a::as)) = cost (cost (cost w a) (layer as)) a := by
  rw [layer, cost_put, cost_put, cost_put]
  rfl

theorem clause_cost (xs : List (V n)) (w : Nat) :
    cost w (clause xs) = xs.length + 1 + w := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [clause, cost, ih, List.length_cons]
    change 1 + _ = _
    omega

def volume (sets : List (List (V n))) : Nat :=
  (sets.map (fun xs => xs.length + 1)).sum

theorem clause_rows (sets : List (List (V n))) (w : Nat) :
    cost w (layer (sets.map clause)) = 2 + 2*w + 3 * volume sets := by
  induction sets generalizing w with
  | nil =>
    change (1+w) + (1+w) = 2 + 2*w + 3*0
    omega
  | cons xs sets ih =>
    rw [List.map_cons, cost_cons, clause_cost, ih, clause_cost]
    have e : volume (xs::sets) = xs.length + 1 + volume sets := by
      unfold volume
      rw [List.map_cons, List.sum_cons]
    rw [e]
    omega

theorem all_rows (is : List (V n)) (sets : List (List (V n))) (w : Nat) :
    cost w (layer (is.map undo ++ sets.map clause)) =
      2 + 2*w + 3 * volume sets + 6 * is.length := by
  induction is generalizing w with
  | nil =>
    exact clause_rows sets w
  | cons i is ih =>
    have undo_cost (v : Nat) : cost v (undo i) = 1 + (1+v) := rfl
    rw [List.map_cons, List.cons_append, cost_cons, undo_cost, ih, undo_cost, List.length_cons]
    omega

theorem names_length (n : Nat) : (allNames n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => erw [allNames, List.length_cons, List.length_map, ih]

theorem arity (sets : List (List (V n))) : (rule (rows sets)).arity = 2*n + 4 := by
  have q : slots n = 2*n + 1 := by
    clear sets
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [slots, ih]
      omega
  change slots n + 3 = _
  omega

/-- Exact number of leaves in J's written body, including both copies
of the innermost x and every occurrence created by the outer test. -/
theorem leaves (sets : List (List (V n))) :
    cost 1 (layer (rows sets)) = 31 + 18*n + 9 * volume sets := by
  have proj (v : Nat) : cost v (project n) = (1+v) + (v+v) := rfl
  rw [rows, cost_cons, proj, all_rows, proj, names_length]
  omega

end FrontierResearch.Encoding

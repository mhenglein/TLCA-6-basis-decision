import FrontierResearch.Head
import FrontierResearch.Controls

/-! The fresh variable is the sole free name in context 1. -/
namespace FrontierResearch.Counts
open T Parallel Head

theorem wk0 (f : T 0) (σ : V 1 → T 1) : sub σ (wk f) = wk f := by
  unfold wk
  erw [sub_ren, ← sub_renaming f (n := 1) some]
  congr 1
  funext i
  exact Empty.elim i

/-- A left inverse must apply its input to a fixed finite number of arguments.
The free variable here is the sole name in context 1. -/
theorem count (f g : T 0)
    (p : Conv (wk f ⬝ (wk g ⬝ var none)) (var none)) :
    ∃ u k, Path (wk f ⬝ var none) u ∧ Spine (n := 1) none u k := by
  let σ : V 1 → T 1 := cons (wk g ⬝ var none) Empty.elim
  have h : Path (sub σ (wk f ⬝ var none)) (var none) := by
    rw [sub, wk0]
    exact expose_name p
  obtain ⟨u, j, k, steps, head, _⟩ := trace h .base
  cases j with
  | none => exact ⟨_, _, steps, head⟩
  | some i => exact Empty.elim i

/-- Test a two-parameter body by replacing its older variable by z and
its newer one by z z. Only a projection to the older variable can pass. -/
def probe : V 2 → T 1 := cons (var none ⬝ var none) (cons (var none) Empty.elim)

theorem projection (s : T 2) (p : Conv (sub probe s) (var none)) :
    Path s (var (some none)) := by
  obtain ⟨u, j, k, steps, head, rest⟩ := trace (expose_name p) .base
  cases j with
  | none =>
    have e : Spine (n := 1) none (probe none) 1 := .push .base
    have bad := ((head.substitute (σ := probe) e).bare rest).1
    rw [Nat.add_comm] at bad
    cases bad
  | some i =>
    cases i with
    | some i => exact Empty.elim i
    | none =>
      have e : Spine (n := 1) none (probe (some none)) 0 := .base
      have eq := ((head.substitute (σ := probe) e).bare rest).1
      rw [Nat.zero_add] at eq
      cases eq
      cases head
      exact steps

abbrev z : T 1 := var none

theorem wk2 (f : T 0) (σ : V 2 → T 1) : sub σ (wk (wk f)) = wk f := by
  unfold wk
  erw [sub_ren, sub_ren, ← sub_renaming f (n := 1) some]
  congr 1
  funext i
  exact Empty.elim i

theorem eraser (e : T 0) (p : Conv (wk e ⬝ z ⬝ (z ⬝ z)) z) (m : T 1) :
    Path (wk e ⬝ z ⬝ m) z := by
  let body : T 2 := wk (wk e) ⬝ var (some none) ⬝ var none
  have test : Conv (sub probe body) z := by
    unfold body
    rw [sub, sub, wk2]
    exact p
  have h := (projection body test).substitute (cons m (cons z Empty.elim))
  unfold body at h
  rw [sub, sub, wk2] at h
  exact h

/-- An arbitrary list of arguments, recorded only by its length. -/
inductive Args (base : T n) : T n → Nat → Prop
  | nil : Args base base 0
  | snoc {t a k} : Args base t k → Args base (t ⬝ a) (k + 1)

theorem args_sub {i : V n} {s k} (p : Spine i s k) (σ : V n → T m) :
    Args (σ i) (sub σ s) k := by
  induction p with
  | base => exact .nil
  | push _ ih => exact .snoc ih

def Adds (f : T 0) (k : Nat) : Prop :=
  ∀ m : T 1, ∃ u, Path (wk f ⬝ m) u ∧ Args m u k

theorem adds_of_inverse (f g : T 0) (p : Conv (wk f ⬝ (wk g ⬝ z)) z) :
    ∃ k, Adds f k := by
  obtain ⟨_, k, path, shape⟩ := count f g p
  refine ⟨k, fun m => ?_⟩
  let σ : V 1 → T 1 := cons m Empty.elim
  have q := path.substitute σ
  rw [sub, wk0] at q
  exact ⟨_, q, args_sub shape σ⟩

theorem path_left {s t : T n} (p : Path s t) (a : T n) :
    Path (s ⬝ a) (t ⬝ a) := by
  induction p with
  | refl => exact .refl _
  | more move _ ih => exact .more (.left move) ih

theorem Args.combine {s t u v : T n} {i j} (p : Args s t i)
    (path : Path s u) (q : Args v u j) :
    ∃ b, Path t b ∧ Args v b (j + i) := by
  induction p with
  | nil => exact ⟨_, path, q⟩
  | snoc _ ih =>
    obtain ⟨_, steps, rest⟩ := ih
    exact ⟨_, path_left steps _, .snoc rest⟩

def chain (f : α → T 0) (xs : List α) (base : T 1) : T 1 :=
  xs.foldr (fun i a => wk (f i) ⬝ a) base

theorem chain_adds {f : α → T 0} {k : α → Nat} (h : ∀ i, Adds (f i) (k i))
    (xs : List α) (base : T 1) :
    ∃ u, Path (chain f xs base) u ∧ Args base u (xs.map k).sum := by
  induction xs with
  | nil => exact ⟨_, .refl _, .nil⟩
  | cons i is ih =>
    obtain ⟨_, outer, args⟩ := h i (chain f is base)
    obtain ⟨_, inner, tail⟩ := ih
    obtain ⟨_, rest, result⟩ := args.combine inner tail
    rw [List.map_cons, List.sum_cons, Nat.add_comm]
    exact ⟨_, outer.trans rest, result⟩

theorem path_tail {s t : T n} {i} (a : Path s t) (b : Path s (var i)) :
    Path t (var i) := by
  induction a with
  | refl => exact b
  | more move _ ih =>
    cases b with
    | refl => cases move
    | more other rest =>
      cases move.unique other
      exact ih rest

theorem args_expose {t : T 1} {n} (p : Args t u n)
    (q : ∀ a, Path (t ⬝ a) z) :
    (u = t ∧ n = 0) ∨ ∃ v k, Path u v ∧ Spine (n := 1) none v k ∧ n = k+1 := by
  induction p with
  | nil => exact .inl ⟨rfl, rfl⟩
  | snoc _ ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨_, _, path, head, rfl⟩
    · exact ⟨_, _, q _, .base, rfl⟩
    · exact ⟨_, _, path_left path _, .push head, rfl⟩

theorem choose_finite {n} (p : V n → Nat → Prop) (h : ∀ i, ∃ k, p i k) :
    ∃ k : V n → Nat, ∀ i, p i (k i) := by
  induction n with
  | zero => exact ⟨Empty.elim, fun i => Empty.elim i⟩
  | succ n ih =>
    obtain ⟨last, yes⟩ := h none
    obtain ⟨rest, valid⟩ := ih (fun i => p (some i)) (fun i => h (some i))
    refine ⟨extend last rest, fun i => ?_⟩
    cases i with
    | none => exact yes
    | some i => exact valid i

/-- A single assignment of the counts works for every list, including the
empty list. An element occurring twice contributes its count twice. -/
theorem exact_one {n : Nat} (e : T 0) (f g : V n → T 0)
    (proj : Conv (wk e ⬝ z ⬝ (z ⬝ z)) z)
    (inv : ∀ i, Conv (wk (f i) ⬝ (wk (g i) ⬝ z)) z) :
    ∃ k : V n → Nat, ∀ xs : List (V n),
      Conv (chain f xs (wk e ⬝ z)) z → (xs.map k).sum = 1 := by
  have found := fun i => adds_of_inverse (f i) (g i) (inv i)
  obtain ⟨k, h⟩ := choose_finite (fun i => Adds (f i)) found
  refine ⟨k, fun xs test => ?_⟩
  obtain ⟨_, steps, args⟩ := chain_adds h xs (wk e ⬝ z)
  have last := path_tail steps (expose_name test)
  rcases args_expose args (eraser e proj) with ⟨rfl, _⟩ | ⟨_, _, path, head, eq⟩
  · have bad := path_tail (path_left last z) (eraser e proj z)
    have impossible : Spine (n := 1) none (z ⬝ z) 1 := .push .base
    have eq := (impossible.bare bad).1
    cases eq
  · have bare := head.bare (path_tail path last)
    rw [eq, bare.1]

def flipRule : Rule := ⟨2, .fork (.leaf none) (.leaf (some none))⟩

def fixed : List Rule := [Controls.I, K, flipRule]

def first (k : Nat) : T 0 :=
  if k = 0 then Controls.I.term else flipRule.term ⬝ Controls.I.term

def second (k : Nat) : T 0 :=
  if k = 0 then Controls.I.term else K.term

theorem elementary (k : Nat) : Built fixed (first k) ∧ Built fixed (second k) := by
  have i : Built fixed Controls.I.term := .atom (.head _)
  have e : Built fixed K.term := .atom (.tail _ (.head _))
  have t : Built fixed flipRule.term := .atom (.tail _ (.tail _ (.head _)))
  unfold first second
  split
  · exact ⟨i, i⟩
  · exact ⟨.ap t i, e⟩

theorem identity (a : T 1) : Conv (wk Controls.I.term ⬝ a) a :=
  Conv.beta (m := 0) (var none) a Empty.elim

theorem flip (a b : T 1) : Conv (wk flipRule.term ⬝ a ⬝ b) (b ⬝ a) :=
  .trans (.ap (Conv.beta (m := 0)
     (lam (var none ⬝ var (some none))) a Empty.elim) (.refl b))
     (Conv.beta (m := 1) (var none ⬝ var (some none)) b (cons a Empty.elim))

theorem selected (k : Nat) (h : k ≠ 0) :
    Conv (wk (first k) ⬝ (wk K.term ⬝ z)) z := by
  rw [first, if_neg h]
  exact .trans (flip (wk Controls.I.term) (wk K.term ⬝ z)) (k_two z _)

theorem inverse (k : Nat) : Conv (wk (first k) ⬝ (wk (second k) ⬝ z)) z := by
  by_cases eq : k = 0
  · rw [first, second, if_pos eq, if_pos eq]
    exact .trans (identity _) (identity _)
  · rw [second, if_neg eq]
    exact selected _ eq

theorem realize (k : α → Nat) (xs : List α) :
    let u := chain (fun i => first (k i)) xs (wk K.term ⬝ z)
    ((xs.map k).sum = 0 → Conv u (wk K.term ⬝ z)) ∧
    ((xs.map k).sum = 1 → Conv u z) := by
  induction xs with
  | nil => exact ⟨fun _ => .refl _, fun h => by cases h⟩
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons]
    let m := chain (fun i => first (k i)) is (wk K.term ⬝ z)
    change (_ → Conv (wk (first (k i)) ⬝ m) _) ∧ (_ → Conv (wk (first (k i)) ⬝ m) _)
    by_cases e : k i = 0
    · rw [first, if_pos e, e, Nat.zero_add]
      exact ⟨fun h => .trans (identity m) (ih.1 h), fun h => .trans (identity m) (ih.2 h)⟩
    · constructor
      · intro h
        exact (e (Nat.eq_zero_of_add_eq_zero_right h)).elim
      · intro h
        have zero : (is.map k).sum = 0 := by
          cases eq : k i with
          | zero => exact (e eq).elim
          | succ a =>
            rw [eq, Nat.succ_add] at h
            exact Nat.eq_zero_of_add_eq_zero_left (Nat.succ.inj h)
        exact .trans (.ap (.refl _) (ih.1 zero)) (selected _ e)

/-- Exact-one constraints over a finite set of indexed elements. For every
appearing element a solution necessarily assigns either zero or one. -/
def Sums (sets : List (List (V n))) : Prop :=
  ∃ k : V n → Nat, ∀ xs ∈ sets, (xs.map k).sum = 1

/-- The assignment predicate allows testing both arbitrary closed lambda
terms and the restricted, explicitly constructible expressions. -/
def Tests (allow : T 0 → Prop) (sets : List (List (V n))) : Prop :=
  ∃ (e : T 0) (f g : V n → T 0), allow e ∧ (∀ i, allow (f i) ∧ allow (g i)) ∧
    Conv (wk e ⬝ z ⬝ (z ⬝ z)) z ∧
    (∀ i, Conv (wk (f i) ⬝ (wk (g i) ⬝ z)) z) ∧
    ∀ xs ∈ sets, Conv (chain f xs (wk e ⬝ z)) z

theorem read_tests {allow : T 0 → Prop} {sets : List (List (V n))}
    (h : Tests allow sets) : Sums sets := by
  obtain ⟨e, f, g, _, _, proj, inv, clauses⟩ := h
  obtain ⟨k, eq⟩ := exact_one e f g proj inv
  exact ⟨k, fun xs mem => eq xs (clauses xs mem)⟩

theorem write_tests {sets : List (List (V n))} (h : Sums sets) :
    Tests (Built fixed) sets := by
  obtain ⟨k, valid⟩ := h
  exact ⟨K.term, fun i => first (k i), fun i => second (k i),
    .atom (.tail _ (.head _)), fun i => elementary (k i), k_two z _,
    fun i => inverse (k i), fun xs mem => (realize k xs).2 (valid xs mem)⟩

theorem tests_iff (sets : List (List (V n))) :
    Tests (Built fixed) sets ↔ Sums sets := ⟨read_tests, write_tests⟩

theorem empty_clause (allow : T 0 → Prop) :
    ¬ Tests allow ([[]] : List (List (V 0))) := by
  intro h
  obtain ⟨_, ok⟩ := read_tests h
  have bad := ok [] (.head _)
  cases bad

theorem single_clause :
    Tests (Built fixed) ([[none]] : List (List (V 1))) := by
  refine write_tests ⟨fun _ => 1, fun xs h => ?_⟩
  cases h with
  | head => rfl
  | tail _ h => cases h

end FrontierResearch.Counts

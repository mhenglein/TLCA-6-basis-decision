import FrontierResearch.Force

/-! Application to a whole tuple. One row suffices for any projection.
There are four selectors for the program and six for the returned tuple. -/
namespace FrontierResearch.Tests
open T Head Parallel Cancel Force Counts

/-- Apply in binder order, giving the newest name its argument last. -/
def call (f : T d) : {n : Nat} → (V n → T d) → T d
  | 0, _ => f
  | _+1, σ => call f (fun i => σ (some i)) ⬝ σ none

def feed (f : Body d) : {n : Nat} → (V n → Body d) → Body d
  | 0, _ => f
  | _+1, σ => .fork (feed f (fun i => σ (some i))) (σ none)

theorem run_feed (f : Body (d+1)) (σ : V n → Body (d+1)) (τ : V d → T 0) :
    Guard.test τ (feed f σ) = call (Guard.test τ f) (fun i => Guard.test τ (σ i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [feed, call]
    exact congrArg (fun t => t ⬝ Guard.test τ (σ none)) (ih (fun i => σ (some i)))

theorem sub_call (f : T d) (σ : V n → T d) (τ : V d → T m) :
    sub τ (call f σ) = call (sub τ f) (fun i => sub τ (σ i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [call, sub, call, ih]

theorem supply (t : T n) (σ : V n → T 1) :
    Conv (call (wk (close n t)) σ) (sub σ t) := by
  induction n with
  | zero =>
    have e : σ = fun i => var (n := 1) (some i) := by
      funext i
      exact Empty.elim i
    rw [e]
    erw [sub_renaming t (n := 1) some]
    exact .refl _
  | succ n ih =>
    let τ := fun i : V n => σ (some i)
    have p := ih (lam t) τ
    have eq : cons (σ none) τ = σ := by funext i; cases i <;> rfl
    have q := Conv.beta t (σ none) τ
    rw [eq] at q
    exact (.trans (.ap p (.refl _)) q)

def proj (i : V n) : Rule := ⟨n, .leaf i⟩

def Selects (f : T 1) (i : V n) := ∀ σ : V n → T 1, Conv (call f σ) (σ i)

theorem selects (i : V n) : Selects (wk (proj i).term) i :=
  fun σ => supply (var i) σ

theorem specialize_call (f : T 0) (σ : V n → T 1) :
    sub σ (call (sub (n := n) Empty.elim f) var) = call (wk f) σ := by
  rw [sub_call]
  erw [closed_sub]
  rfl

theorem check_proj (f : T 0) (i : V n) :
    Conv (call (wk f) (choose i)) z ↔ Selects (wk f) i := by
  constructor
  · intro ok σ
    rw [← specialize_call] at ok
    have p := (one_position i _ ok).substitute σ
    erw [specialize_call] at p
    exact steps_conv p.steps
  · intro good
    have p := good (choose i)
    rw [choose, if_pos rfl] at p
    exact p

def all : (n : Nat) → List (V n)
  | 0 => []
  | n+1 => none :: (all n).map some

theorem every (i : V n) : i ∈ all n := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    cases i with
    | none => exact .head _
    | some i => exact .tail _ (List.mem_map_of_mem (ih i))

def insert (x : α) (xs : V n → α) : V (n+1) → α
  | none => x
  | some i => xs i

def stack (q : V m → α) : (n : Nat) → (V n → α) → V (m+n) → α
  | 0, _ => q
  | n+1, r => insert (r none) (stack q n (fun i => r (some i)))

def first : (n : Nat) → V 4 → V (4+n)
  | 0, i => i
  | n+1, i => some (first n i)

def second (m : Nat) : (n : Nat) → V n → V (m+n)
  | 0, i => Empty.elim i
  | _+1, none => none
  | n+1, some i => some (second m n i)

theorem slot (q : V m → α) (r : V n → α) (i : V n) :
    stack q n r (second m n i) = r i := by
  induction n with
  | zero => exact Empty.elim i
  | succ n ih =>
    cases i with
    | none => rfl
    | some i => exact ih (fun j => r (some j)) i

abbrev g : V 12 := none
abbrev eraser : V 12 := some none
def q (i : V 4) : V 12 := some (some (first 6 i))
def r (i : V 6) : V 12 := some (some (second 4 6 i))

def table (G K' : α) (Q : V 4 → α) (R : V 6 → α) : V 12 → α :=
  insert G (insert K' (stack Q 6 R))

def literal : V 12 → Rule := table Force.rule K proj proj
def assignment (i : V 12) := (literal i).term

theorem lookup_q (i : V 4) : literal (q i) = proj i := rfl
theorem lookup_r (i : V 6) : literal (r i) = proj i := slot proj proj i

abbrev Row := Body 13
abbrev hole : Row := .leaf none
def name (i : V 12) : Row := .leaf (some i)
def poison : Row := .fork hole hole

def single (i j : V n) : Row := if j = i then hole else poison
def projection (s : V 12) (i : V n) := feed (name s) (single i)

theorem run_single (σ : V 12 → T 0) (i j : V n) :
    Guard.test σ (single i j) = choose i j := by
  unfold single choose
  split <;> rfl

theorem certify (σ : V 12 → T 0) (s : V 12) (i : V n) :
    Conv (Guard.test σ (projection s i)) z ↔ Selects (wk (σ s)) i := by
  rw [projection, run_feed, ← check_proj]
  have e : (fun j => Guard.test σ (single i j)) = choose i := funext (run_single σ i)
  rw [e]
  rfl

def delayed : Nat → Row
  | 0 => hole
  | n+1 => .fork (name eraser) (delayed n)

def leading := Body.fork (feed (n := 5) (name g) (fun _ => poison)) (delayed 6)

def embed5 := second 1 5

def copy (i : V 5) := Body.fork (feed (name g) (single i)) (name (r (embed5 i)))

theorem run_leading (σ : V 12 → T 0) :
    Guard.test σ leading = Force.probe (σ g) (wk (σ eraser)) := rfl

theorem run_copy (σ : V 12 → T 0) (i : V 5) :
    Guard.test σ (copy i) = five (wk (σ g)) (choose i) ⬝ wk (σ (r (embed5 i))) := by
  change Guard.test σ (feed (name g) (single i)) ⬝ _ = _
  rw [run_feed]
  have e : (fun j => Guard.test σ (single i j)) = choose i := funext (run_single σ i)
  rw [e]
  rfl

abbrev fst₂ : V 2 := some none
abbrev mark : V 6 := some i₁

def pack6 (a : T 1) (σ : V 5 → T 1) : V 6 → T 1 :=
  stack (m := 1) (fun _ => a) 5 σ

def rest (extra : Row) : List Row :=
  projection eraser fst₂ ::
  ((all 4).map (fun i => projection (q i) i) ++
   (all 6).map (fun i => projection (r i) i) ++
   (all 5).map copy ++ [extra])

def rows (extra : Row) := leading :: rest extra

structure Data (σ : V 12 → T 0) : Prop where
  erase : Erases (wk (σ eraser))
  four : ∀ i, Selects (wk (σ (q i))) i
  six : ∀ i, Selects (wk (σ (r i))) i

theorem read_data {σ : V 12 → T 0} {extra : Row}
    (pass : Passes σ (rows extra)) : Data σ := by
  constructor
  · have e := (certify σ eraser fst₂).mp (pass _ (.tail _ (.head _)))
    intro u v
    exact e (cons v (cons u Empty.elim))
  · intro i
    apply (certify σ (q i) i).mp
    apply pass
    refine .tail _ (.tail _ ?_)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun i => projection (q i) i) (every i))))
  · intro i
    apply (certify σ (r i) i).mp
    apply pass
    refine .tail _ (.tail _ ?_)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := fun i => projection (r i) i) (every i))))

theorem extra_ok {σ : V 12 → T 0} {extra : Row}
    (pass : Passes σ (rows extra)) : Conv (Guard.test σ extra) z :=
  pass _ (.tail _ (.tail _ (List.mem_append_right _ (.head _))))

/-- Every projection selects correctly on arbitrary terms, including
the unknown terms that were already built when the last input arrived. -/
theorem checks (extra : Row) : Checks g leading (rest extra) := by
  intro σ pass
  have data := read_data (extra := extra) pass
  refine ⟨?_, wk (σ eraser),data.erase,run_leading σ⟩
  intro i
  refine ⟨wk (σ (r (embed5 i))),?_,?_⟩
  · intro a τ
    have sel := data.six (embed5 i) (pack6 a τ)
    have e : pack6 a τ (embed5 i) = τ i := slot (m := 1) (fun _ => a) τ i
    rw [e] at sel
    exact sel
  · rw [← run_copy]
    exact pass _ (.tail _ (.tail _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := copy) (every i))))))

theorem literal_data : Data assignment := by
  constructor
  · exact fun u v => k_two u v
  · intro i
    exact selects i
  · intro i
    unfold assignment
    rw [lookup_r]
    exact selects i

theorem literal_rule : Act (wk (assignment g)) :=
  fun σ h => supply body.term (cons h σ)

theorem erase_all {e : T 1} (law : Erases e)
    {u : T 1} (a : Args (delay e n) u n) : Conv u z := by
  induction n generalizing u with
  | zero => cases a; exact .refl _
  | succ n ih =>
    obtain ⟨v,p⟩ := first_arg a
    obtain ⟨w,args,eq⟩ := base_change p (law _ v)
    exact eq.trans (ih args)

theorem head_ok : Conv (Guard.test assignment leading) z := by
  rw [run_leading]
  let τ := fun _ : V 5 => z ⬝ z
  refine (literal_rule τ (delay (wk (assignment eraser)) 6)).trans ?_
  apply erase_all literal_data.erase (n := 6)
  exact .snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil)))))

theorem copy_ok (i : V 5) : Conv (Guard.test assignment (copy i)) z := by
  rw [run_copy]
  let u := wk (assignment (r (embed5 i)))
  refine (literal_rule (choose i) u).trans ?_
  let a := sub (cons u (choose i)) payload.term
  have h := literal_data.six (embed5 i) (pack6 a (choose i))
  have e : pack6 a (choose i) (embed5 i) = choose i i :=
    slot (m := 1) (fun _ => a) (choose i) i
  rw [e, choose, if_pos rfl] at h
  exact h

theorem literal_pass {extra : Row} (ok : Conv (Guard.test assignment extra) z) :
    Passes assignment (rows extra) := by
  intro a ha
  simp only [rows, rest, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
    or_false] at ha
  rcases ha with rfl | rfl | (((⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩) | rfl)
  · exact head_ok
  · exact (certify _ _ _).mpr (selects fst₂)
  · exact (certify _ _ _).mpr (literal_data.four i)
  · exact (certify _ _ _).mpr (literal_data.six i)
  · exact copy_ok i
  · exact ok

end FrontierResearch.Tests

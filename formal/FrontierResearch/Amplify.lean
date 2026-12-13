import FrontierResearch.Guard

/-! Repeated guard rows with a six-argument head. -/
namespace FrontierResearch.Amplify
open T Parallel Head Guard Cancel Counts

def seven (as : List (Body (n+1))) : List (Body (n+1)) :=
  as.flatMap (fun t => List.replicate 7 t)

def fill1 (a t : T 1) : T 1 := sub (fun _ => t) a

def z1 : T 1 := @var 1 (none : V 1)

def wrap1 : List (T 1) → T 1 → T 1
  | [], b => b
  | a :: as, b => fill1 a (fill1 (wrap1 as b) a)

theorem fill1_fill1 (a b t : T 1) :
    fill1 a (fill1 b t) = fill1 (fill1 a b) t := by
  unfold fill1
  rw [sub_sub]

theorem fill1_ap (a b t : T 1) :
    fill1 (a ⬝ b) t = fill1 a t ⬝ fill1 b t := rfl

theorem fill1_refl (a : T 1) : fill1 a z1 = a := by
  have e : (fun _ : V 1 => z1) = (fun i => var (id i)) := by
    funext i
    cases i with
    | none => rfl
    | some j => exact Empty.elim j
  unfold fill1
  rw [e, sub_renaming, ren_id]

theorem fill1_wk (t : T 0) (u : T 1) : fill1 (wk t) u = wk t := by
  change sub (fun _ : V 1 => u)
      (@ren 0 1 (fun i : V 0 => Option.some i) t) =
    @ren 0 1 (fun i : V 0 => Option.some i) t
  rw [← @sub_renaming 0 1 t (fun i : V 0 => Option.some i), sub_sub]
  congr 1
  funext i
  exact Empty.elim i

theorem put_test (σ : V m → T 0) (ρ : V n → V m)
    (u : Body (m+1)) (a : Body (n+1)) :
    Guard.test σ (Guard.put ρ u a) =
      fill1 (Guard.test (fun i => σ (ρ i)) a) (Guard.test σ u) := by
  induction a with
  | leaf i =>
    cases i with
    | none => rfl
    | some i =>
      change wk (σ (ρ i)) = fill1 (wk (σ (ρ i))) (Guard.test σ u)
      rw [fill1_wk]
  | fork a b ih_a ih_b =>
    change Guard.test σ (Guard.put ρ u a) ⬝ Guard.test σ (Guard.put ρ u b) =
      fill1 (Guard.test (fun i => σ (ρ i)) a ⬝
        Guard.test (fun i => σ (ρ i)) b) (Guard.test σ u)
    rw [fill1_ap, ih_a, ih_b]

theorem layer_test (σ : V (n+2) → T 0) (as : List (Body (n+1))) :
    Guard.test σ (Guard.layer as) =
      wrap1 (as.map (Guard.test (fun i => σ (Guard.old i))))
        (Guard.test σ (Guard.core n)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [Guard.layer]
    rw [put_test, put_test, put_test]
    have hσ : (fun i => σ (id i)) = σ := by
      funext i
      rfl
    rw [hσ]
    rw [ih]
    simp only [List.map_cons]
    change fill1 (test (fun i => σ (Guard.old i)) a)
        (fill1 (wrap1 (List.map (test (fun i => σ (Guard.old i))) as)
        (test σ (Guard.core n)))
          (fill1 (test (fun i => σ (Guard.old i)) a) z1)) = _
    simp only [wrap1]
    rw [fill1_refl]

theorem outer (σ : V (n+2) → T 0) (a : Body (n+1))
    (as : List (Body (n+1))) :
    ∃ s : V 1 → T 1,
      Guard.test σ (Guard.layer (seven (a :: as))) =
        sub s (Guard.test (fun i => σ (Guard.old i)) a) := by
  let A := Guard.test (fun i => σ (Guard.old i)) a
  let B := wrap1
    (List.map (Guard.test (fun i => σ (Guard.old i)))
      (List.replicate 6 a ++ seven as))
    (Guard.test σ (Guard.core n))
  refine ⟨fun _ => fill1 B A, ?_⟩
  rw [layer_test]
  change wrap1
      (List.map (Guard.test (fun i => σ (Guard.old i)))
        (List.replicate 7 a ++ seven as))
      (Guard.test σ (Guard.core n)) = fill1 A (fill1 B A)
  have hrep : List.replicate 7 a = a :: List.replicate 6 a := by rfl
  rw [hrep]
  change wrap1
      (A :: List.map (Guard.test (fun i => σ (Guard.old i)))
        (List.replicate 6 a ++ seven as))
      (Guard.test σ (Guard.core n)) = _
  rfl

/-- Expose the only free name with exactly r pending arguments. -/
def Hit (t : T 1) (r : Nat) : Prop :=
  ∃ u, Path t u ∧ Spine (n := 1) none u r

theorem left_hit {a b : T 1} {r} (p : Hit (fill1 a b) r) :
    ∃ k, Hit a k := by
  obtain ⟨u, path, h⟩ := p
  unfold fill1 at path
  obtain ⟨v, i, k, pre, hd, _⟩ := Head.trace path h
  cases i with
  | none => exact ⟨k, v, pre, hd⟩
  | some i => exact Empty.elim i

theorem as_args {i : V n} {u k} (h : Spine i u k) : Args (var i) u k := by
  induction h with
  | base => exact .nil
  | push _ ih => exact .snoc ih

theorem as_spine {i : V n} {u k} (h : Args (var i) u k) : Spine i u k := by
  induction h with
  | nil => exact .base
  | snoc _ ih => exact .push ih

theorem add_hit {a b : T 1} {k l} (p : Hit a k) (q : Hit b l) :
    Hit (fill1 a b) (l + k) := by
  obtain ⟨u, path, h⟩ := p
  obtain ⟨w, hb, sb⟩ := q
  have av : Args b (fill1 u b) k := args_sub h (fun _ => b)
  obtain ⟨y, py, ay⟩ := av.combine hb (as_args sb)
  exact ⟨y, (path.substitute (fun _ => b)).trans py, as_spine ay⟩

theorem count_unique {a : T 1} {k l} (p : Hit a k) (q : Hit a l) : k = l := by
  obtain ⟨v, pv, hv⟩ := p
  obtain ⟨w, pw, hw⟩ := q
  obtain ⟨_, path, h⟩ := expose ((steps_conv pv.steps).symm.trans (steps_conv pw.steps)) hw
  exact (same_spine hv path h).2

theorem factor {a b : T 1} {r l} (p : Hit (fill1 a b) r) (q : Hit b l) :
    ∃ d, Hit a d ∧ l + d = r := by
  obtain ⟨d, hd⟩ := left_hit p
  exact ⟨d, hd, count_unique (add_hit hd q) p⟩

def block (a : T 1) : Nat → T 1 → T 1
  | 0, c => c
  | n+1, c => fill1 a (fill1 (block a n c) a)

def iter (a : T 1) : Nat → T 1
  | 0 => z1
  | n+1 => fill1 (iter a n) a

/-- Keep the last n copies as a suffix under substitution. -/
theorem inner (a c : T 1) (n : Nat) :
    ∃ d, block a n c = fill1 d (iter a n) := by
  induction n with
  | zero => exact ⟨c, (fill1_refl c).symm⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨fill1 a d, ?_⟩
    rw [block, hd, iter]
    simp only [← fill1_fill1]

theorem iter_hit {a : T 1} {k} (p : Hit a k) (n : Nat) : Hit (iter a n) (k * n) := by
  induction n with
  | zero => exact ⟨_, .refl _, .base⟩
  | succ n ih =>
    rw [iter, Nat.mul_succ, Nat.add_comm]
    exact add_hit ih p

theorem path_zero {a : T 1} (p : Hit a 0) : Path a z1 := by
  obtain ⟨_, path, h⟩ := p
  cases h
  exact path

theorem strip_block {a c : T 1} {r} (ha : Hit a 0) (n : Nat)
    (p : Hit (block a n c) r) : Hit c r := by
  induction n with
  | zero => exact p
  | succ n ih =>
    let t := fill1 (block a n c) a
    have eq : Conv (fill1 a t) t :=
      conv_substitute (steps_conv (path_zero ha).steps) (fun _ => t)
    obtain ⟨_, path, h⟩ := p
    have tail : Hit t r := expose (eq.symm.trans (steps_conv path.steps)) h
    obtain ⟨d, hd, he⟩ := factor tail ha
    rw [Nat.zero_add] at he
    subst d
    exact ih hd

theorem seven_hit {a c : T 1} (p : Hit (block a 7 c) 6) : Hit a 0 ∧ Hit c 6 := by
  obtain ⟨k, h⟩ := left_hit (a := a) (b := fill1 (block a 6 c) a) p
  obtain ⟨d, hd⟩ := inner a c 7
  have copy := p
  rw [hd] at copy
  obtain ⟨_, _, e⟩ := factor copy (iter_hit h 7)
  have : k = 0 := by omega
  subst k
  exact ⟨h, strip_block h 7 p⟩

theorem wrap_block (a : T 1) (as : List (T 1)) (b : T 1) (n : Nat) :
    wrap1 (List.replicate n a ++ as) b = block a n (wrap1 as b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, wrap1, block, ih]

theorem rows (f : α → T 1) (as : List α) (b : T 1)
    (h : Hit (wrap1 ((as.flatMap (fun a => List.replicate 7 a)).map f) b) 6) :
    ∀ a ∈ as, Path (f a) z1 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_replicate, wrap_block] at h
    obtain ⟨first, tail⟩ := seven_hit h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact path_zero first
    · exact ih tail x hx

/-- Seven copies suffice even if the enclosing guard exposes six arguments. -/
theorem extract (σ : V (n+2) → T 0) (as : List (Body (n+1))) {v : T 1}
    (p : Path (Guard.test σ (Guard.layer (seven as))) v)
    (h : Spine (n := 1) none v 6) :
    ∀ a ∈ as, Path (Guard.test (fun i => σ (Guard.old i)) a) Counts.z := by
  rw [layer_test] at p
  exact rows (Guard.test (fun i => σ (Guard.old i))) as (Guard.test σ (Guard.core n))
    ⟨v, p, h⟩

end FrontierResearch.Amplify

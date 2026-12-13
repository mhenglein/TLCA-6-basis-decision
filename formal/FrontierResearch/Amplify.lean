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

end FrontierResearch.Amplify

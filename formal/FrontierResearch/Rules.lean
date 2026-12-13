import FrontierResearch.Tests

/-! A family of thirteen proper rules. Only the first depends on the
list of tests. The other twelve are exactly the literal assignment. -/
namespace FrontierResearch.Rules
open T Head Cancel Consume Force Tests Counts

def basis (bs : List Row) : List Rule := Guard.rule bs :: (all 12).map literal

theorem thirteen (bs : List Row) : (basis bs).length = 13 := by
  rw [basis, List.length_cons, List.length_map]
  rfl

theorem fifteen (bs : List Row) : (Guard.rule bs).arity = 15 := rfl

theorem has (bs : List Row) (i : V 12) : literal i ∈ basis bs :=
  .tail _ (List.mem_map_of_mem (every i))

theorem hasK (bs : List Row) : K ∈ basis bs := has bs Tests.eraser

theorem stack_all (P : α → Prop) (q : V 4 → α) (r : V n → α)
    (left : ∀ i, P (q i)) (right : ∀ j, P (r j)) : ∀ i, P (stack q n r i) := by
  induction n with
  | zero => exact left
  | succ n ih =>
    intro i
    cases i with
    | none => exact right none
    | some j => exact ih (fun i => r (some i)) (fun i => right (some i)) j

theorem table_all {P : Rule → Prop} (hr : P Force.rule) (hk : P K)
    (h4 : ∀ i : V 4, P (proj i)) (h6 : ∀ i : V 6, P (proj i)) :
    ∀ i, P (literal i) := by
  intro i
  cases i with
  | none => exact hr
  | some i =>
    cases i with
    | none => exact hk
    | some j => exact stack_all P proj proj h4 h6 j

theorem arities {bs : List Row} {u : Rule} (hu : u ∈ basis bs) :
    u.arity = 2 ∨ u.arity = 4 ∨ u.arity = 6 ∨ u.arity = 15 := by
  rcases List.mem_cons.mp hu with rfl | tail
  · exact .inr (.inr (.inr rfl))
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp tail
  exact table_all (P := fun s => s.arity = 2 ∨ s.arity = 4 ∨ s.arity = 6 ∨ s.arity = 15)
    (.inr (.inr (.inl rfl))) (.inl rfl) (fun _ => .inr (.inl rfl))
    (fun _ => .inr (.inr (.inl rfl))) i

theorem members (bs : List Row) : Members (basis bs) bs := by
  intro m d hd
  rcases List.mem_cons.mp hd with idJ | tail
  · exact .inr (.inr idJ)
  obtain ⟨i,_,hi⟩ := List.mem_map.mp tail
  have kind : (∃ j, (literal i).body = .leaf j) ∨ literal i = Force.rule :=
    table_all (P := fun u => (∃ j, u.body = .leaf j) ∨ u = Force.rule)
      (.inr rfl) (.inl ⟨_,rfl⟩) (fun _ => .inl ⟨_,rfl⟩) (fun _ => .inl ⟨_,rfl⟩) i
  rw [hi] at kind
  exact kind.imp_right Or.inl

theorem guarded (bs : List Row) :
    Complete (basis bs) ↔ Guard.Solves (basis bs) bs := by
  apply Guard.guard_iff _ _ (hasK bs) (.head _)
  intro m d mem
  rcases members bs d mem with ⟨i,rfl⟩ | idR | idJ
  · cases i with
    | none => exact .inr (.inl rfl)
    | some i => exact .inl True.intro
  · unfold Force.rule at idR
    cases idR
    exact .inr (.inl rfl)
  · exact .inr (.inr idJ)

theorem same_tests (B : List Rule) (a b : List Row) (h : ∀ t, t ∈ a ↔ t ∈ b) :
    Guard.Solves B a ↔ Guard.Solves B b := by
  constructor
  · rintro ⟨σ,trees,pass⟩
    exact ⟨σ,trees,fun t mem => pass _ ((h t).mpr mem)⟩
  · rintro ⟨σ,trees,pass⟩
    exact ⟨σ,trees,fun t mem => pass _ ((h t).mp mem)⟩

theorem yes (extra : Row) (bs : List Row)
    (same : ∀ t, t ∈ bs ↔ t ∈ rows extra) (ok : Conv (Guard.test assignment extra) z) :
    Complete (basis bs) := by
  apply (guarded bs).mpr
  apply (same_tests _ bs (rows extra) same).mpr
  exact ⟨assignment,fun i => Built.atom (has bs i),literal_pass ok⟩

theorem recover (extra : Row) (bs : List Row)
    (same : ∀ t, t ∈ bs ↔ t ∈ rows extra) (bar : Barrier leading (rest extra) bs)
    (complete : Complete (basis bs)) :
    ∃ σ : V 12 → T 0, Data σ ∧ Act (wk (σ Tests.g)) ∧ Conv (Guard.test σ extra) z := by
  have sol := (same_tests _ bs (rows extra) same).mp ((guarded bs).mp complete)
  obtain ⟨σ,pass,act⟩ := Force.force (hasK bs) (members bs) (checks extra) bar sol
  exact ⟨σ,read_data (extra := extra) pass,act,extra_ok (extra := extra) pass⟩

end FrontierResearch.Rules

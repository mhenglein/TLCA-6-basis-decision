import FrontierResearch.Consume

/-! Craig's lower bound, for closed beta representation. -/
namespace FrontierResearch.Minimum
open T Parallel Head Consume Cancel

def Projection (B : List Rule) := ∃ n, ∃ i : V n, (⟨n,.leaf i⟩ : Rule) ∈ B

theorem final {s t : T d} (m : Move s t) (run : Running B s)
    (i : V d) (eq : t = var i) : Projection B := by
  cases m with
  | left => cases eq
  | beta b a =>
    cases run with
    | ap f _ =>
      cases f with
      | @head n b σ tail _ =>
        rw [plug_sub] at eq
        cases tail with
        | binder => cases eq
        | body u mem =>
          cases u with
          | leaf j => exact ⟨_,j,mem⟩
          | fork => cases eq

theorem last_step {s t : T d} (p : Path s t) (run : Running B s)
    (i : V d) (eq : t = var i) : s = var i ∨ Projection B := by
  induction p with
  | refl => exact .inl eq
  | more h _ ih =>
    rcases ih (advance h run) eq with e | e
    · exact .inr (final h run i e)
    · exact .inr e

theorem projection (h : Complete B) : Projection B := by
  obtain ⟨w,built,c⟩ := h K.term
  let a := var (n := 2) (some none)
  let b := var (n := 2) none
  have eq : Conv (sub Empty.elim w ⬝ a ⬝ b) a :=
    (Conv.ap (.ap (conv_substitute c Empty.elim) (.refl _)) (.refl _)).trans (k_two _ _)
  have tree : Tree B (sub Empty.elim w ⬝ a ⬝ b) :=
    .ap (.ap (from_closed built) (.name _)) (.name _)
  rcases last_step (expose_name eq) (start tree) (some none) rfl with e | e
  · cases e
  · exact e

def isLeaf : Rule → Prop
  | ⟨_,.leaf _⟩ => True
  | ⟨_,.fork _ _⟩ => False

theorem two (h : Complete B) : ∃ p ∈ B, ∃ q ∈ B, p ≠ q := by
  obtain ⟨n,i,mem⟩ := projection h
  obtain ⟨m,u,σ,hu,_,eq⟩ := required h
  cases u with
  | leaf j =>
    cases j with
    | none => exact (excluded (b := .leaf none) (.inr rfl) σ eq).elim
    | some j => exact (excluded (b := .leaf (some j)) (.inl True.intro) σ eq).elim
  | fork a b =>
    refine ⟨_,mem,_,hu,?_⟩
    intro e
    have leaf : isLeaf ⟨n,.leaf i⟩ := True.intro
    rw [e] at leaf
    exact leaf

theorem at_most_one (single : ∀ p ∈ B, ∀ q ∈ B, p = q) : ¬ Complete B := by
  intro h
  obtain ⟨p,hp,q,hq,ne⟩ := two h
  exact ne (single p hp q hq)

theorem singleton (r : Rule) : ¬ Complete [r] := by
  apply at_most_one
  intro p hp q hq
  exact (List.mem_singleton.mp hp).trans (List.mem_singleton.mp hq).symm

theorem sharp : Complete [S,K] ∧ ¬ Complete [K] ∧ ¬ Complete [] :=
  ⟨sk_complete,singleton K,empty_incomplete⟩

end FrontierResearch.Minimum

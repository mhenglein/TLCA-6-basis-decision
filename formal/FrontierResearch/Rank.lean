import FrontierResearch.RankForce

/-! Three distinct rules, all of arity at most three. -/
namespace FrontierResearch.Rank
open T Diagonal Binary
open RankRows (program K' S' before j)
open RankPack (J replace tab)
open RankMachine (R)

def input (m : CL) := RankPack.input (program m)

theorem zero {m : CL} (eq : Eqv m (numeral 0)) : Complete (input m) :=
  RankPack.ready (RankRows.yes eq)

theorem one {m : CL} (eq : Eqv m (numeral 1)) : ¬ Complete (input m) := by
  intro complete
  obtain ⟨σ,pass,act⟩ := RankForce.recover (RankPack.hasK _) (RankForce.first _ complete)
    (RankForce.classify _)
  exact RankRows.no eq pass act

theorem separates : Separates (fun m => Complete (input m)) := ⟨zero,one⟩
theorem positive : Complete (input (numeral 0)) := zero (.refl _)
theorem negative : ¬ Complete (input (numeral 1)) := one (.refl _)

theorem fixed (m : CL) : input m = [J (program m),K,R] := rfl

theorem distinct (m : CL) : (input m).Nodup := by
  have diff : J (program m) ≠ R := by
    intro eq
    have p : Triad.latest (J (program m)) := eq.symm ▸ (show Triad.latest R from rfl)
    change (some none : V 3) = none at p
    cases p
  have sizes : J (program m) ≠ K := fun eq => (by decide : 3 ≠ 2) (congrArg Rule.arity eq)
  have rest : K ≠ R := fun eq => (by decide : 2 ≠ 3) (congrArg Rule.arity eq)
  simp only [fixed, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, sizes, diff, rest, not_false_eq_true, and_self]

theorem size (m : CL) : (input m).length = 3 := rfl

theorem arity {m : CL} {r : Rule} (mem : r ∈ input m) : r.arity ≤ 3 := by
  rw [fixed] at mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact Nat.le_refl 3
  rcases List.mem_cons.mp tail with rfl | last
  · exact (by decide : 2 ≤ 3)
  cases List.mem_singleton.mp last
  exact Nat.le_refl 3

theorem subst_words (σ : V d → Body n) (b : Body d) (l : V n → Word) :
    Binary.body l (replace σ b) = Binary.body (fun i => Binary.body l (σ i)) b := by
  induction b with
  | leaf => rfl
  | fork _ _ f g => rw [replace, Binary.body, Binary.body, f, g]

theorem builds {p : Bool → CL} {f : CL → Body d} (σ : V d → Body n) (h : Builds p f) :
    Builds p (fun m => replace σ (f m)) := by
  intro l hl
  simp only [subst_words]
  exact h (fun i m => Binary.body (fun j => l j m) (σ i)) (fun i => tree_const (σ i) l hl)

theorem variable_body (p : Bool → CL) : Builds p (fun m => RankPack.body (program m)) :=
  builds tab (f := fun m => j (program m))
    (TriadWriter.layer_build p K' S' TriadRows.kr before)

theorem writer (p : Bool → CL) : Prints p (fun m => Binary.rules (input m)) := by
  have b := variable_body p (fun i _ => Binary.variableWord i) (fun _ => Binary.fixed _)
  exact ((Binary.fixed (unary 3)).cat b).join (Binary.fixed (Binary.rules [K,R]))

theorem obstruction (M : Turing.TM n a) (ok : ∀ m, Turing.Correct M (input m)) : False :=
  TriadWriter.no_machine input writer separates M ok

theorem restricted (M : Turing.TM n a)
    (ok : ∀ L : List Rule, L.Nodup → L.length = 3 →
      (∀ r ∈ L, r.arity ≤ 3) → Turing.Correct M L) : False :=
  obstruction M (fun m => ok _ (distinct m) (size m) (fun _ => arity))

end FrontierResearch.Rank

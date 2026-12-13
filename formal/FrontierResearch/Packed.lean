import FrontierResearch.PackedDecision
import FrontierResearch.PackedMachine

/-! Undecidability with K and one arbitrary proper rule of arity three.
Both bounds are attained on the same family. -/
namespace FrontierResearch.Packed
open T Diagonal
open TriadRows (Row kr gr g e H)
open PackedDecision (Scheme tasks Realizes Selects)
open PackedMachine (state)
open PackedProbe (copy1 copy2)

def scheme : Scheme where
  rule := PackedMachine.body
  codeK := state Body.fork kr gr 0 gr
  codeS := state Body.fork kr gr 2 gr
  marker := RankMachine.tag Body.fork kr 4

theorem shape : PackedActual.Shape scheme.rule := by
  intro n a b h
  exact ⟨PackedMachine.step T.ap a b (h ⬝ h ⬝ h ⬝ h ⬝ h),rfl⟩

theorem marked : Realizes scheme := by
  intro σ law act
  exact PackedMachine.laws (g := wk (σ g)) law act

theorem selects : Selects scheme.rule := by
  intro a σ pass i
  have law := PackedProbe.erase pass
  match i with
  | none =>
    refine ⟨TriadSelect.selector (H σ) 2,?_,pass copy2 (.tail _ (.tail _ (.tail _ (.head _))))⟩
    intro τ
    exact PackedMachine.read2 law (τ e) (τ g)
  | some none =>
    refine ⟨TriadSelect.selector (H σ) 1,?_,pass copy1 (.tail _ (.tail _ (.head _)))⟩
    intro τ
    exact PackedMachine.read1 law (τ e) (τ g)

theorem six : PackedForce.Six scheme.rule := by
  intro W
  exact .push (.push (.push (.push (.push (.push .base)))))

def U := PackedDecision.variableRule scheme
def input := PackedDecision.input scheme

theorem fixed (m : CL) : input m = [⟨3,U m⟩,K] := rfl

theorem distinct (m : CL) : (input m).Nodup := by
  have diff : (⟨3,U m⟩ : Rule) ≠ K := fun e => (by decide : 3 ≠ 2) (congrArg Rule.arity e)
  simp only [fixed,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    or_false,diff,not_false_eq_true,and_self]

theorem size (m : CL) : (input m).length = 2 := rfl

theorem arity {m : CL} {r : Rule} (hr : r ∈ input m) : r.arity ≤ 3 := by
  rw [fixed] at hr
  rcases List.mem_cons.mp hr with rfl | tail
  · exact Nat.le_refl 3
  cases List.mem_singleton.mp tail
  exact (by decide : 2 ≤ 3)

theorem zero {m : CL} (eq : Eqv m (numeral 0)) : Complete (input m) :=
  PackedDecision.zero shape marked eq

theorem one {m : CL} (eq : Eqv m (numeral 1)) : ¬ Complete (input m) :=
  PackedDecision.one six selects marked eq

theorem separates : Separates (fun m => Complete (input m)) := ⟨zero,one⟩
theorem positive : Complete (input (numeral 0)) := zero (.refl _)
theorem negative : ¬ Complete (input (numeral 1)) := one (.refl _)

theorem writer (p : Bool → CL) : Binary.Prints p (fun m => Binary.rules (input m)) :=
  PackedDecision.writer scheme p

theorem obstruction (M : Turing.TM n a) (ok : ∀ m, Turing.Correct M (input m)) : False :=
  TriadWriter.no_machine input writer separates M ok

/-- A single ternary application tree is the entire variable input. -/
theorem with_K (M : Turing.TM n a)
    (ok : ∀ b : Body 3, Turing.Correct M [⟨3,b⟩,K]) : False :=
  obstruction M (fun m => ok (U m))

theorem restricted (M : Turing.TM n a)
    (ok : ∀ L : List Rule, L.Nodup → L.length = 2 →
      (∀ r ∈ L, r.arity ≤ 3) → Turing.Correct M L) : False :=
  obstruction M (fun m => ok _ (distinct m) (size m) (fun _ => arity))

end FrontierResearch.Packed

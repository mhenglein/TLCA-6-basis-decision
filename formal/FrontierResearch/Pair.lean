import FrontierResearch.PairProof
import FrontierResearch.PairBuild
import FrontierResearch.Triad

/-! A fixed first projection K and one variable proper six-argument rule. -/
namespace FrontierResearch.Pair
open T Parallel Diagonal
open TriadRows (Row before)
open PairBuild (sel nest combined embed selected lifted nestBody)
open PairTrace (env chain gate)
open PairProof (Six Joint)
open Binary (Prints Builds tree_const)

def choose (s : T n) : T (n+2) :=
  sel (wk (wk s)) (var (some none)) (var none)

theorem apply_two (s : T n) (p q : T (n+1)) :
    sub (env p q) (choose s) = sel (wk s) p q := by
  have e : sub (env p q) (wk (wk s)) = wk s := by
    unfold wk
    erw [sub_ren,sub_ren]
    exact sub_renaming (n := n+1) s some
  unfold choose sel
  simp only [sub,e]
  rfl

theorem iterate (s : T n) (p : T (n+1)) (m : Nat) :
    chain (choose s) p m = nest (wk s) p (var none) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain,apply_two,ih,nest]

theorem combine (s : T n) (p j : T (n+1)) :
    combined s p j = gate (choose s) p j := by
  rw [gate,apply_two,iterate]
  rfl

theorem joint (r j : Body 5) : Joint (PairBuild.body r j) r j embed := by
  intro d σ
  refine ⟨choose (σ PairBuild.oldest),?_⟩
  rw [PairBuild.run,combine]

theorem six : Six TriadSelect.body := by
  intro d σ
  exact .push (.push (.push (.push (.push (.push .base)))))

def U (m : CL) : Body 6 :=
  PairBuild.body TriadSelect.body (PairProof.guard (Triad.program m))

def input (m : CL) := PairProof.input (U m)

theorem fixed (m : CL) : input m = [⟨6,U m⟩,K] := rfl

theorem distinct (m : CL) : (input m).Nodup := by
  have diff : (⟨6,U m⟩ : Rule) ≠ K := fun e => (by decide : 6 ≠ 2) (congrArg Rule.arity e)
  simp only [fixed,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
    or_false,diff,not_false_eq_true,and_self]

theorem size (m : CL) : (input m).length = 2 := rfl

theorem arity {m : CL} {r : Rule} (hr : r ∈ input m) : r.arity ≤ 6 := by
  rw [fixed] at hr
  rcases List.mem_cons.mp hr with rfl | rest
  · exact Nat.le_refl 6
  cases List.mem_singleton.mp rest
  exact (by decide : 2 ≤ 6)

theorem include_triple (m : CL) : Complete (Triad.input m) → Complete (input m) := by
  obtain ⟨simR,simJ⟩ := PairBuild.simulate TriadSelect.body (PairProof.guard (Triad.program m))
  apply PairProof.transfer
  intro r hr
  rw [Triad.fixed] at hr
  rcases List.mem_cons.mp hr with rfl | more
  · exact simJ
  rcases List.mem_cons.mp more with rfl | last
  · exact ⟨_,.atom (.tail _ (.head _)),.refl _⟩
  cases List.mem_singleton.mp last
  exact simR

theorem zero {m : CL} (eq : Eqv m (numeral 0)) : Complete (input m) :=
  include_triple m (Triad.zero eq)

theorem one {m : CL} (eq : Eqv m (numeral 1)) : ¬ Complete (input m) := by
  intro complete
  obtain ⟨σ,law,act,ok⟩ := PairProof.recover six Triad.readback
    (joint _ (PairProof.guard (Triad.program m))) complete
  rw [Triad.calculation] at ok
  exact program_one_not (Triad.implement law act) eq ok

theorem separates : Separates (fun m => Complete (input m)) := ⟨zero,one⟩
theorem positive : Complete (input (numeral 0)) := zero (.refl _)
theorem negative : ¬ Complete (input (numeral 1)) := one (.refl _)

/-- Only the right branch varies. The seven inner choices are fixed syntax. -/
theorem writer (p : Bool → CL) : Prints p (fun m => Binary.rules (input m)) := by
  let left := lifted TriadSelect.body
  let d := nestBody selected left (.leaf none) 7
  have varying : Builds p (fun m => PairProof.guard (Triad.program m)) :=
    TriadWriter.layer_build p Triad.codeK Triad.codeS TriadRows.kr before
  have arm := varying.put embed (tree_const d)
  have start : Builds p (fun _ => Body.fork selected (.fork selected left)) := tree_const _
  have full : Builds p U := (start.fork arm).fork (tree_const selected)
  have print := full (fun i _ => Binary.variableWord i) (fun i => Binary.fixed _)
  exact ((Binary.fixed (Binary.unary 6)).cat print).join (Binary.fixed (Binary.rules [K]))

theorem obstruction (M : Turing.TM n a) (ok : ∀ m, Turing.Correct M (input m)) : False :=
  TriadWriter.no_machine input writer separates M ok

/-- The only input information that changes is the body b. -/
theorem with_K (M : Turing.TM n a)
    (ok : ∀ b : Body 6, Turing.Correct M [⟨6,b⟩,K]) : False :=
  obstruction M (fun m => ok (U m))

theorem restricted (M : Turing.TM n a)
    (ok : ∀ L : List Rule, L.Nodup → L.length = 2 →
      (∀ r ∈ L, r.arity ≤ 6) → Turing.Correct M L) : False :=
  obstruction M (fun m => ok _ (distinct m) (size m) (fun _ => arity))

end FrontierResearch.Pair

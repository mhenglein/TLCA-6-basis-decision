import FrontierResearch.PackedActual

/-! Discharge the machine statement once the marked operations are given.
The marker in this construction need not be the eraser. -/
namespace FrontierResearch.PackedDecision
open T Parallel Diagonal Binary Counts
open TriadRows (Row Env g e run H)
open PackedProbe
open PackedActual (Shape lit)
open Force (Passes)

structure Scheme where
  rule : Row
  codeK : Row
  codeS : Row
  marker : Row

def tasks (s : Scheme) := TriadWriter.program s.codeK s.codeS s.marker
def variableRule (s : Scheme) (m : CL) := PackedSwitch.body s.rule (checker (tasks s m))
def input (s : Scheme) (m : CL) := PackedSwitch.input s.rule (checker (tasks s m))
def actual (s : Scheme) (m : CL) := lit s.rule (checker (tasks s m))
def Realizes (s : Scheme) :=
  ∀ σ : Env, Force.Erases (H σ) → Acts s.rule σ →
    Laws (run σ s.codeK) (run σ s.codeS) (run σ s.marker)

theorem meaning (s : Scheme) (σ : Env) (m : CL) :
    run σ (TriadWriter.code s.codeK s.codeS s.marker m) =
      eval (run σ s.codeK) (run σ s.codeS) (run σ s.marker) m := by
  induction m with
  | s | k => rfl
  | ap f y hf hy =>
    change run σ (TriadWriter.code s.codeK s.codeS s.marker f) ⬝
      run σ (TriadWriter.code s.codeK s.codeS s.marker y) ⬝ run σ s.marker = _
    rw [hf,hy]
    rfl

theorem calculation (s : Scheme) (σ : Env) (m : CL) :
    run σ (tasks s m) =
      eval (run σ s.codeK) (run σ s.codeS) (run σ s.marker) (.ap m .k) ⬝ z ⬝ run σ s.marker := by
  rw [← meaning]
  rfl

theorem wk_lit (t : T 0) : wk t = sub (n := 1) Empty.elim t := by
  unfold wk
  erw [← sub_renaming t (n := 1) some]
  congr 1
  funext i
  exact Empty.elim i

theorem literal {s : Scheme} (shape : Shape s.rule) (m : CL) :
    Acts s.rule (actual s m) := by
  intro a b h
  unfold PackedProbe.call H
  rw [wk_lit,wk_lit]
  exact PackedActual.apply_pair shape (checker (tasks s m)) a b h

theorem zero {s : Scheme} (shape : Shape s.rule) (works : Realizes s)
    {m : CL} (eq : Eqv m (numeral 0)) : Complete (input s m) := by
  let σ := actual s m
  let a := tasks s m
  have law : Force.Erases (H σ) := fun x y => k_two x y
  have act := literal shape m
  have read1 (x y : T 1) : Conv (PackedProbe.call T.ap (H σ) (wk (σ g)) x y (k ⬝ k)) x := by
    unfold PackedProbe.call H
    rw [wk_lit,wk_lit]
    exact PackedActual.left shape (checker a) x y
  have read2 (x y : T 1) : Conv (PackedProbe.call T.ap (H σ) (wk (σ g)) x y (k ⬝ (k ⬝ k))) y := by
    unfold PackedProbe.call H
    rw [wk_lit,wk_lit]
    exact PackedActual.right shape (checker a) x y
  have pass : Passes σ (rows a) := by
    intro v mem
    simp only [rows,rest,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · refine (act (z ⬝ z) (z ⬝ z) (Force.delay (H σ) 6)).trans ?_
      obtain ⟨c,h⟩ := shape (z ⬝ z) (z ⬝ z) (Force.delay (H σ) 6)
      change Conv (sub (PackedSwitch.slots (z ⬝ z) (z ⬝ z) (Force.delay (H σ) 6)) s.rule.term) _
      rw [h]
      apply Tests.erase_all law (n := 6)
      exact .snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil)))))
    · exact law z _
    · exact read1 z (z ⬝ z)
    · exact read2 (z ⬝ z) z
    · change Conv (run σ (tasks s m)) z
      rw [calculation]
      exact program_zero (works σ law act) eq
  refine PackedActual.ready (r := s.rule) (a := a) shape ?_
  apply Guard.reveal (as := Amplify.seven (rows a)) σ
  intro t mem
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
  exact pass _ hu

def Selects (r : Row) := ∀ a, ∀ σ, Passes σ (rows a) → Reads r σ

theorem one {s : Scheme} (six : PackedForce.Six s.rule) (reads : Selects s.rule)
    (works : Realizes s) {m : CL} (eq : Eqv m (numeral 1)) : ¬ Complete (input s m) := by
  intro complete
  obtain ⟨σ,pass,act⟩ := PackedForce.recover six (reads _) complete
  have ok : Conv (run σ (tasks s m)) z :=
    pass _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [calculation] at ok
  exact program_one_not (works σ (erase pass) act) eq ok

theorem writer (s : Scheme) (p : Bool → CL) : Prints p (fun m => Binary.rules (input s m)) := by
  have layer : Builds p (fun m => j (tasks s m)) :=
    TriadWriter.layer_build p s.codeK s.codeS s.marker before
  have both := Rank.builds (PackedSwitch.put s.rule) (Rank.builds RankPack.tab layer)
  let sw := PackedSwitch.sw
  have start : Builds p (fun _ => Body.fork sw (.fork sw (PackedSwitch.p s.rule))) := tree_const _
  have full : Builds p (variableRule s) := (start.fork both).fork (tree_const sw)
  have print := full (fun i _ => variableWord i) (fun i => Binary.fixed _)
  exact ((Binary.fixed (unary 3)).cat print).join (Binary.fixed (Binary.rules [K]))

end FrontierResearch.PackedDecision

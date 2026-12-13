import FrontierResearch.Turing

/-! A small writer for the parameterized three-parameter guard family.

The writer is intentionally independent of the concrete thirteen-rule
family in `FrontierResearch.Binary`: it only uses the binary word encoding
and the generic `Builds` interface. -/
namespace FrontierResearch.TriadWriter

open Diagonal Bracket Bracket.E Quotation Binary Guard Amplify Turing

def code (k s h : Body 3) : CL → Body 3
  | .k => k
  | .s => s
  | .ap f x => .fork (.fork (code k s h f) (code k s h x)) h

def program (k s h : Body 3) (m : CL) : Body 3 :=
  .fork (.fork (code k s h (.ap m .k)) (.leaf none)) h

def input (k s h : Body 3) (before : List (Body 3)) (tail : List Rule) (m : CL) : List Rule :=
  Guard.rule (Amplify.seven (before ++ [program k s h m])) :: tail

def joinCode (p : Bool → CL) : CL :=
  fn2 (lit clB ⊚ lit (p true) ⊚ (lit clB ⊚ v 1 ⊚ v 0))

theorem joinCode_write (p : Bool → CL) (a b : Word) :
    Eqv (joinCode p ⋄ Binary.write p a ⋄ Binary.write p b)
      (Binary.write p (Binary.join a b)) := by
  change Eqv (fn2 (lit clB ⊚ lit (p true) ⊚ (lit clB ⊚ v 1 ⊚ v 0)) ⋄
      Binary.write p a ⋄ Binary.write p b)
    (clB ⋄ p true ⋄ (clB ⋄ Binary.write p a ⋄ Binary.write p b))
  exact beta2 (lit clB ⊚ lit (p true) ⊚ (lit clB ⊚ v 1 ⊚ v 0))
    (Binary.write p a) (Binary.write p b)

def combineCode (p : Bool → CL) : CL :=
  fn3 (lit (joinCode p) ⊚ (lit (joinCode p) ⊚ v 1 ⊚ v 0) ⊚ v 2)

theorem combineCode_spec (p : Bool → CL) (h a b : CL) :
    Eqv (combineCode p ⋄ h ⋄ a ⋄ b)
      (joinCode p ⋄ (joinCode p ⋄ a ⋄ b) ⋄ h) := by
  change Eqv (fn3 (lit (joinCode p) ⊚ (lit (joinCode p) ⊚ v 1 ⊚ v 0) ⊚ v 2) ⋄
      h ⋄ a ⋄ b)
    (joinCode p ⋄ (joinCode p ⋄ a ⋄ b) ⋄ h)
  exact beta3 (lit (joinCode p) ⊚ (lit (joinCode p) ⊚ v 1 ⊚ v 0) ⊚ v 2) h a b

theorem build_code (p : Bool → CL) (k s h : Body 3) :
    Builds p (code k s h) := by
  intro l hl
  have hk : Good (fun m => Binary.write p (body (fun i => l i m) k)) :=
    tree_const k l hl
  have hs : Good (fun m => Binary.write p (body (fun i => l i m) s)) :=
    tree_const s l hl
  have hh : Good (fun m => Binary.write p (body (fun i => l i m) h)) :=
    tree_const h l hl
  have hop : Good (fun m => combineCode p ⋄ Binary.write p
      (body (fun i => l i m) h)) := by
    exact (constant (combineCode p)).ap hh
  obtain ⟨d, hd⟩ := recursor hk hs hop
  refine ⟨d, fun m => ?_⟩
  have fold_code : ∀ (l : V 3 → Word) (m : CL),
      Eqv (fold (Binary.write p (body l k)) (Binary.write p (body l s))
        (combineCode p ⋄ Binary.write p (body l h)) m)
        (Binary.write p (body l (code k s h m))) := by
    intro lWord m
    induction m with
    | k => exact .refl _
    | s => exact .refl _
    | ap f x hf hx =>
      let wf := Binary.write p (body lWord (code k s h f))
      let wx := Binary.write p (body lWord (code k s h x))
      let wh := Binary.write p (body lWord h)
      let ff := fold (Binary.write p (body lWord k)) (Binary.write p (body lWord s))
        (combineCode p ⋄ Binary.write p (body lWord h)) f
      let fx := fold (Binary.write p (body lWord k)) (Binary.write p (body lWord s))
        (combineCode p ⋄ Binary.write p (body lWord h)) x
      have hfx : Eqv (joinCode p ⋄ ff ⋄ fx) (joinCode p ⋄ wf ⋄ wx) :=
        Eqv.ap (Eqv.ap (.refl (joinCode p)) hf) hx
      have hinner : Eqv (joinCode p ⋄ wf ⋄ wx)
          (Binary.write p (Binary.join (body lWord (code k s h f))
            (body lWord (code k s h x)))) :=
        joinCode_write p _ _
      have houter : Eqv (joinCode p ⋄
          (Binary.write p (Binary.join (body lWord (code k s h f))
            (body lWord (code k s h x)))) ⋄ wh)
          (Binary.write p (Binary.join
            (Binary.join (body lWord (code k s h f))
              (body lWord (code k s h x))) (body lWord h))) :=
        joinCode_write p _ _
      have hreplace : Eqv
          (joinCode p ⋄ (joinCode p ⋄ ff ⋄ fx) ⋄ wh)
          (joinCode p ⋄ (joinCode p ⋄ wf ⋄ wx) ⋄ wh) := by
        exact Eqv.ap (Eqv.ap (.refl (joinCode p)) hfx) (.refl wh)
      exact (combineCode_spec p wh ff fx).trans
        (hreplace.trans ((Eqv.ap (Eqv.ap (.refl (joinCode p)) hinner) (.refl wh)).trans houter))
  exact (hd m).trans (fold_code (fun i => l i m) m)

theorem build_code_app (p : Bool → CL) (k s h : Body 3) :
    Builds p (fun m => code k s h (.ap m .k)) := by
  intro l hl
  have hc : Good (fun m => Binary.write p (body (fun i => l i m) (code k s h m))) :=
    build_code p k s h l hl
  have hk : Good (fun m => Binary.write p (body (fun i => l i m) (code k s h .k))) :=
    tree_const (code k s h .k) l hl
  have hh : Good (fun m => Binary.write p (body (fun i => l i m) h)) :=
    tree_const h l hl
  obtain ⟨d, hd⟩ := (((constant (combineCode p)).ap hh).ap hc).ap hk
  refine ⟨d, fun m => ?_⟩
  have j := combineCode_spec p
    (Binary.write p (body (fun i => l i m) h))
    (Binary.write p (body (fun i => l i m) (code k s h m)))
    (Binary.write p (body (fun i => l i m) (code k s h .k)))
  have inner := joinCode_write p
    (body (fun i => l i m) (code k s h m))
    (body (fun i => l i m) (code k s h .k))
  have outer := joinCode_write p
    (Binary.join (body (fun i => l i m) (code k s h m))
      (body (fun i => l i m) (code k s h .k)))
    (body (fun i => l i m) h)
  have middle : Eqv
      (joinCode p ⋄ (joinCode p ⋄
        Binary.write p (body (fun i => l i m) (code k s h m)) ⋄
        Binary.write p (body (fun i => l i m) (code k s h .k))) ⋄
        Binary.write p (body (fun i => l i m) h))
      (joinCode p ⋄ (Binary.write p (Binary.join
        (body (fun i => l i m) (code k s h m))
        (body (fun i => l i m) (code k s h .k)))) ⋄
        Binary.write p (body (fun i => l i m) h)) := by
    exact Eqv.ap (Eqv.ap (.refl (joinCode p)) inner) (.refl _)
  have result := (hd m).trans (j.trans (middle.trans outer))
  simpa [code, Binary.body] using result

theorem build_program (p : Bool → CL) (k s h : Body 3) :
    Builds p (program k s h) := by
  exact (build_code_app p k s h).fork
      (tree_const (n := 3) (.leaf (none : V 3))) |>.fork (tree_const h)

def constRows (before : List (Body 3)) : List (CL → Body 3) :=
  before.map (fun a _ => a)

def tasks (k s h : Body 3) (before : List (Body 3)) : List (CL → Body 3) :=
  (constRows before ++ [program k s h]).flatMap (fun f => List.replicate 7 f)

theorem task_rows (k s h : Body 3) (before : List (Body 3)) (m : CL) :
    (tasks k s h before).map (fun a => a m) =
      Amplify.seven (before ++ [program k s h m]) := by
  unfold tasks constRows Amplify.seven
  rw [List.map_flatMap]
  simp only [List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil,
    List.map_replicate]

theorem layer_wraps (p : Bool → CL) (as : List (CL → Body 3))
    (h : ∀ a ∈ as, Builds p a) :
    Builds p (fun m => Guard.layer (as.map (fun a => a m))) := by
  induction as with
  | nil => exact tree_const _
  | cons a as ih =>
    have first := h a (.head _)
    have rest := ih (fun b hb => h b (.tail _ hb))
    exact first.put Guard.old
      (rest.put id (first.put Guard.old (tree_const (n := 5) (.leaf none))))

theorem task_build (p : Bool → CL) (k s h : Body 3) (before : List (Body 3))
    (f : CL → Body 3) (hf : f ∈ tasks k s h before) : Builds p f := by
  obtain ⟨a, ha, mem⟩ := List.mem_flatMap.mp hf
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp mem
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    exact tree_const b
  · obtain rfl := List.mem_singleton.mp ha
    exact build_program p k s h

theorem layer_build (p : Bool → CL) (k s h : Body 3) (before : List (Body 3)) :
    Builds p (fun m => Guard.layer
      (Amplify.seven (before ++ [program k s h m]))) := by
  have built : Builds p (fun m => Guard.layer
      ((tasks k s h before).map (fun a => a m))) := by
    exact layer_wraps p (tasks k s h before)
      (task_build p k s h before)
  have eq : (fun m => Guard.layer
      ((tasks k s h before).map (fun a => a m))) =
      (fun m => Guard.layer
        (Amplify.seven (before ++ [program k s h m]))) := by
    funext m
    rw [task_rows k s h before m]
  rw [eq] at built
  exact built

theorem writer (p : Bool → CL) (k s h : Body 3) (before : List (Body 3))
    (tail : List Rule) :
    Prints p (fun m => Binary.rules (input k s h before tail m)) := by
  have rows : Builds p (fun m => Guard.layer
      (Amplify.seven (before ++ [program k s h m]))) :=
    layer_build p k s h before
  have bodyRows := rows (fun i _ => variableWord i) (fun i => fixed _)
  have head : Prints p (fun m => Binary.rule
      (Guard.rule (Amplify.seven (before ++ [program k s h m])))) := by
    simpa [Binary.rule, input, Guard.rule] using (fixed (unary 5)).cat bodyRows
  have rest : Prints p (fun _ => Binary.rules tail) := fixed (Binary.rules tail)
  simpa [input, Binary.rules] using head.join rest

theorem build_tape (p : Bool → CL) (nil : CL) (k s h : Body 3)
    (before : List (Body 3)) (tail : List Rule) :
    Good (fun m => Binary.tape p nil
      (Binary.inputBits (input k s h before tail m))) := by
  obtain ⟨d, hd⟩ := Good.ap (writer p k s h before tail) (constant nil)
  exact ⟨d, fun m => (hd m).trans (write_bits p _ nil)⟩

theorem obstruction
    (k s h : Body 3) (before : List (Body 3)) (tail : List Rule)
    (sep : Diagonal.Separates (fun m => Complete (input k s h before tail m)))
    (M : Turing.TM n a)
    (ok : ∀ m, Turing.Correct M (input k s h before tail m)) : False := by
  have tape := build_tape (Turing.digitCode M) .k k s h before tail
  apply Quotation.diagonal sep ((constant (Turing.driver M)).ap tape)
  · intro m hm
    obtain ⟨b, hb, eq⟩ := ok m
    obtain rfl := eq.mpr hm
    exact Turing.computes hb
  · intro m hm
    obtain ⟨b, hb, eq⟩ := ok m
    cases b with
    | true => exact (hm (eq.mp rfl)).elim
    | false => exact Turing.computes hb

end FrontierResearch.TriadWriter

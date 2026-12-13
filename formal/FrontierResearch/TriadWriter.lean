import FrontierResearch.Turing

/-! Write a guard with two shared parameters. Its last test is a marked
SK program. All leaf encodings remain variable during substitution. -/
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

theorem fold_code (p : Bool → CL) (l : V 3 → Word) (k s h : Body 3) (m : CL) :
    Eqv (fold (Binary.write p (body l k)) (Binary.write p (body l s))
      (fn3 (combine p) ⋄ Binary.write p (body l h)) m)
      (Binary.write p (body l (code k s h m))) := by
  induction m with
  | k | s => exact .refl _
  | ap f x hf hx =>
    let z := Binary.write p (body l h)
    let a := Binary.write p (body l (code k s h f))
    let b := Binary.write p (body l (code k s h x))
    exact (Eqv.ap (.ap (.refl (fn3 (combine p) ⋄ z)) hf) hx).trans
      (beta3 (combine p) z a b)

theorem build_code (p : Bool → CL) (k s h : Body 3) : Builds p (code k s h) := by
  intro l hl
  have hk := tree_const k l hl
  have hs := tree_const s l hl
  have hh := tree_const h l hl
  obtain ⟨d,proof⟩ := recursor hk hs ((constant (fn3 (combine p))).ap hh)
  exact ⟨d,fun m => (proof m).trans (fold_code p (fun i => l i m) k s h m)⟩

theorem build_program (p : Bool → CL) (k s h : Body 3) :
    Builds p (program k s h) :=
  (((build_code p k s h).fork (tree_const k) |>.fork (tree_const h)).fork
    (tree_const (n := 3) (.leaf none))).fork (tree_const h)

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

theorem no_machine (family : CL → List Rule)
    (print : ∀ p, Prints p (fun m => rules (family m)))
    (sep : Diagonal.Separates (fun m => Complete (family m)))
    (M : Turing.TM n a)
    (ok : ∀ m, Turing.Correct M (family m)) : False := by
  have tape : Good (fun m => Binary.tape (digitCode M) .k (inputBits (family m))) := by
    obtain ⟨d,hd⟩ := Good.ap (print (digitCode M)) (constant .k)
    exact ⟨d,fun m => (hd m).trans (write_bits _ _ .k)⟩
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

theorem obstruction
    (k s h : Body 3) (before : List (Body 3)) (tail : List Rule)
    (sep : Diagonal.Separates (fun m => Complete (input k s h before tail m)))
    (M : Turing.TM n a)
    (ok : ∀ m, Turing.Correct M (input k s h before tail m)) : False :=
  no_machine _ (fun p => writer p k s h before tail) sep M ok

end FrontierResearch.TriadWriter

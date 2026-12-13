import FrontierResearch.RankMachine

/-! Five tests on two supplied parameters, carried by the same guard as
before. The triple will supply the parameters by unpacking two trees. -/
namespace FrontierResearch.RankRows
open T TriadHead Diagonal Counts
open TriadRows (Row Env g e gr kr hole bad run H delayed checkK )
open RankMachine (body R args state)
open Force (Erases Passes choose)

def leading : Row := .fork (.fork (.fork gr bad) bad) (delayed 6)
def copy1 : Row := .fork (.fork (.fork gr hole) bad) (TriadRows.indexRow 1)
def copy2 : Row := .fork (.fork (.fork gr bad) hole) (TriadRows.indexRow 2)
def before : List Row := [leading, checkK, copy1, copy2]
def rest (a : Row) := [checkK,copy1,copy2,a]
def rows (a : Row) := leading :: rest a

def K' : Row := state Body.fork kr gr 0 gr
def S' : Row := state Body.fork kr gr 2 gr
def program := TriadWriter.program K' S' kr
def j (a : Row) : Body 5 := Guard.layer (Amplify.seven (rows a))

theorem erase {a : Row} {σ : Env} (ok : Passes σ (rows a)) : Erases (H σ) := by
  have p := (Tests.check_proj (σ e) Tests.fst₂).mp (ok checkK (.tail _ (.head _)))
  intro x y
  exact p (cons y (cons x Empty.elim))

theorem checks (a : Row) : Checks body g leading (rest a) := by
  intro σ pass
  have law := erase (a := a) pass
  refine ⟨?_,H σ,law,rfl⟩
  intro i
  match i with
  | none =>
    refine ⟨TriadSelect.selector (H σ) 2,?_,pass copy2 (.tail _ (.tail _ (.tail _ (.head _))))⟩
    intro τ
    exact TriadSelect.c5_read2 law (RankMachine.core _ (τ e) (τ g)) (τ e) (τ g) (τ e) (τ g)
  | some none =>
    refine ⟨TriadSelect.selector (H σ) 1,?_,pass copy1 (.tail _ (.tail _ (.head _)))⟩
    intro τ
    exact TriadSelect.c5_read1 law (RankMachine.core _ (τ e) (τ g)) (τ e) (τ g) (τ e) (τ g)

theorem meaning (σ : Env) (m : CL) :
    run σ (TriadWriter.code K' S' kr m) = eval (run σ K') (run σ S') (H σ) m := by
  induction m with
  | s | k => rfl
  | ap f y hf hy =>
    change run σ (TriadWriter.code K' S' kr f) ⬝
      run σ (TriadWriter.code K' S' kr y) ⬝ H σ = _
    rw [hf,hy]
    rfl

theorem calculation (σ : Env) (m : CL) :
    run σ (program m) = eval (run σ K') (run σ S') (H σ) (.ap m .k) ⬝ z ⬝ H σ := by
  rw [← meaning]
  rfl

theorem implement {σ : Env} (law : Erases (H σ)) (act : Act body (wk (σ g))) :
    Laws (run σ K') (run σ S') (H σ) :=
  RankMachine.laws law act

def lit : Env := cons R.term (cons K.term Empty.elim)
theorem literal_act : Act body (wk (lit g)) := fun σ h => Tests.supply body.term (cons h σ)
theorem literal_erase : Erases (H lit) := fun x y => k_two x y

theorem yes {m : CL} (eq : Eqv m (numeral 0)) :
    Conv (sub lit (lam (lam (lam (j (program m)).term)))) S.term := by
  have pass : Passes lit (rows (program m)) := by
    intro v mem
    simp only [rows,rest,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · refine (literal_act (args (z ⬝ z) (z ⬝ z)) (Force.delay (H lit) 6)).trans ?_
      apply Tests.erase_all (literal_erase) (n := 6)
      exact .snoc (.snoc (.snoc (.snoc (.snoc (.snoc .nil)))))
    · exact literal_erase z _
    · exact RankMachine.left (literal_erase) (literal_act) z (z ⬝ z)
    · exact RankMachine.right (literal_erase) (literal_act) (z ⬝ z) z
    · change Conv (run lit (program m)) z
      rw [calculation]
      exact program_zero (implement (literal_erase) (literal_act)) eq
  apply Guard.reveal (as := Amplify.seven (rows (program m))) lit
  intro t mem
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
  exact pass _ hu

theorem no {m : CL} (eq : Eqv m (numeral 1)) {σ : Env}
    (pass : Passes σ (rows (program m))) (act : Act body (wk (σ g))) : False := by
  have ok : Conv (run σ (program m)) z :=
    pass _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  rw [calculation] at ok
  exact program_one_not (implement (erase pass) act) eq ok

end FrontierResearch.RankRows

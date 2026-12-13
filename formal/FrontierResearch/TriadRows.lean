import FrontierResearch.TriadHead
import FrontierResearch.Machine

/-! The shared tests on k and G. The last row is supplied by the program.
Separating the readback interface keeps the guard proof independent of the
details of the five-way selector. -/
namespace FrontierResearch.TriadRows
open T Counts TriadHead
open Force (Erases Passes choose)

abbrev Row := Body 3
abbrev Env := V 2 → T 0
abbrev g : V 2 := none
abbrev e : V 2 := some none
abbrev gr : Row := .leaf (some g)
abbrev kr : Row := .leaf (some e)
abbrev hole : Row := .leaf none
abbrev bad : Row := .fork hole hole
abbrev run (σ : Env) := Guard.test σ
abbrev H (σ : Env) := wk (σ e)

def indexRow : Nat → Row
  | 0 => kr
  | n+1 => .fork kr (indexRow n)

def delayed : Nat → Row
  | 0 => hole
  | n+1 => .fork kr (delayed n)

def leading : Row := .fork (Tests.feed gr (fun _ : V 4 => bad)) (delayed 6)
def checkK : Row := .fork (.fork kr hole) bad

def level : V 4 → Nat
  | none => 4
  | some none => 3
  | some (some none) => 2
  | some (some (some _)) => 1

def cells (i j : V 4) : Row := if j = i then hole else bad
def copy (i : V 4) : Row := .fork (Tests.feed gr (cells i)) (indexRow (level i))

def before := leading :: checkK :: (Tests.all 4).map copy
def rest (a : Row) := checkK :: ((Tests.all 4).map copy ++ [a])
def rows (a : Row) := leading :: rest a

theorem run_copy (σ : Env) (i : V 4) :
    run σ (copy i) = Tests.call (wk (σ g)) (choose i) ⬝ run σ (indexRow (level i)) := by
  change Guard.test σ (Tests.feed gr (cells i)) ⬝ _ = _
  rw [Tests.run_feed]
  have q : (fun j => Guard.test σ (cells i j)) = choose i := by
    funext j
    unfold cells choose
    split <;> rfl
  rw [q]
  rfl

theorem erase {a : Row} {σ : Env} (pass : Passes σ (rows a)) : Erases (H σ) := by
  have p := (Tests.check_proj (σ e) Tests.fst₂).mp (pass checkK (.tail _ (.head _)))
  intro u v
  exact p (cons v (cons u Empty.elim))

def Readback (b : Body 5) :=
  ∀ σ : Env, Erases (H σ) → ∀ (i : V 4) (τ : V 4 → T 1),
    Conv (sub (cons (run σ (indexRow (level i))) τ) b.term) (τ i)

theorem controls {b : Body 5} (read : Readback b) (a : Row) :
    Checks b g leading (rest a) := by
  intro σ pass
  have law := erase (a := a) pass
  refine ⟨?_, H σ,law,rfl⟩
  intro i
  refine ⟨_,read σ law i,?_⟩
  rw [← run_copy]
  exact pass _ (.tail _ (.tail _ (List.mem_append_left _
    (List.mem_map_of_mem (Tests.every i)))))

def literal (b : Body 5) : Env :=
  cons (Rule.term ⟨5,b⟩) (cons K.term Empty.elim)

theorem literal_act (b : Body 5) : Act b (wk (literal b g)) :=
  fun σ u => Tests.supply b.term (cons u σ)

theorem literal_erase (b : Body 5) : Erases (H (literal b)) := fun s t => k_two s t

theorem genuine {b : Body 5} (read : Readback b) (a : Row)
    (lead : Conv (run (literal b) leading) z)
    (ok : Conv (run (literal b) a) z) : Guard.Solves (basis b (rows a)) (rows a) := by
  refine ⟨literal b, ?_, ?_⟩
  · intro i
    match i with
    | none => exact .atom (.tail _ (.tail _ (.head _)))
    | some none => exact .atom (.tail _ (.head _))
    | some (some i) => exact Empty.elim i
  intro u mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact lead
  rcases List.mem_cons.mp tail with rfl | more
  · exact literal_erase b z _
  rcases List.mem_append.mp more with m | m
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rw [show Guard.test (literal b) (copy i) = _ from run_copy _ i]
    refine (literal_act b _ _).trans ((read _ (literal_erase b) i _).trans ?_)
    rw [choose,if_pos rfl]
    exact .refl _
  cases List.mem_singleton.mp m
  exact ok

theorem recover {b : Body 5} (shape : Consume.Heads b) (read : Readback b) (a : Row)
    (complete : Complete (basis b (rows a))) :
    ∃ σ : Env, Erases (H σ) ∧ Act b (wk (σ g)) ∧ Conv (run σ a) z := by
  have sol := (guarded shape (rows a)).mp complete
  obtain ⟨σ,pass,act⟩ := force (controls read a) sol
  exact ⟨σ,erase (a := a) pass,act,pass _ (.tail _ (.tail _ (List.mem_append_right _ (.head _))))⟩

end FrontierResearch.TriadRows

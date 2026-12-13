import FrontierResearch.Consume
import FrontierResearch.Counts

/-! Compile a finite list of simultaneous identity tests to a single proper
rule. The older arguments must be built from the very input being tested. -/
namespace FrontierResearch.Guard
open T Parallel Head Cancel Consume

/-- Move the old parameters along ρ and replace all occurrences of the hole. -/
def put (ρ : V n → V m) (u : Body (m+1)) : Body (n+1) → Body (m+1)
  | .leaf none => u
  | .leaf (some i) => .leaf (some (ρ i))
  | .fork a b => .fork (put ρ u a) (put ρ u b)

def run (σ : V n → T 2) (t : Body (n+1)) := sub (give σ) t.term

theorem put_run (σ : V m → T 2) (ρ : V n → V m) (u : Body (m+1)) (a : Body (n+1)) :
    run σ (put ρ u a) = fill (run (fun i => σ (ρ i)) a) (run σ u) := by
  induction a with
  | leaf i =>
    cases i with
    | none => rfl
    | some i => exact (keep_fixed (σ (ρ i)) (run σ u)).symm
  | fork a b left right =>
    unfold run at *
    rw [put, Body.term, Body.term, sub, sub, fill_ap, left, right]

def core (n : Nat) : Body (n+3) :=
  .fork (.fork (.leaf (some (some none))) (.leaf none))
    (.fork (.leaf (some none)) (.leaf none))

def old (i : V n) : V (n+2) := some (some i)

def layer : List (Body (n+1)) → Body (n+3)
  | [] => core n
  | a :: as => put old (put id (put old (.leaf none) a) (layer as)) a

def rule (as : List (Body (n+1))) : Rule := ⟨n+3, layer as⟩

theorem layer_run (σ : V (n+2) → T 2) (as : List (Body (n+1))) :
    run σ (layer as) = wrap (as.map (run (fun i => σ (old i)))) (run σ (core n)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [layer, put_run, put_run, put_run, List.map_cons, wrap]
    change fill _ (fill (run σ (layer as)) (fill _ x)) = _
    rw [ih, fill_refl]

/-- Only one free name, with all older parameters instantiated by closed trees. -/
def test (σ : V n → T 0) (a : Body (n+1)) : T 1 := sub (liftSub σ) a.term

def Solves (B : List Rule) (as : List (Body (n+1))) : Prop :=
  ∃ σ : V n → T 0, (∀ i, Built B (σ i)) ∧ ∀ a ∈ as, Conv (test σ a) Counts.z

def shut : V 2 → T 0 := fun _ => K.term

theorem close_tree (hk : K ∈ B) {t} (h : Tree B t) : Built B (sub shut t) := by
  induction h with
  | name => exact .atom hk
  | ap _ _ left right => exact .ap left right
  | @atom r mem =>
    erw [sub_sub]
    have e : (fun i : V 0 => sub shut (Empty.elim i)) = @var 0 := by
      funext i
      exact Empty.elim i
    rw [e]
    have q := sub_renaming r.term id
    change sub (fun i => var (id i)) r.term = _ at q
    rw [ren_id] at q
    exact q.symm ▸ Built.atom mem

def down : V 3 → T 1 := cons Counts.z (fun _ => wk K.term)

theorem close_run (σ : V n → T 2) (a : Body (n+1)) :
    sub down (run σ a) = test (fun i => sub shut (σ i)) a := by
  unfold run test
  rw [sub_sub]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i =>
    change sub down (sub keep (σ i)) = wk (sub shut (σ i))
    unfold wk
    erw [sub_sub, ren_sub]
    rfl

theorem read {as : List (Body (n+1))} (h : Complete B) (hk : K ∈ B)
    (others : ∀ {m} (d : Body (m+1)), (⟨m+1,d⟩ : Rule) ∈ B →
      Omits d ∨ Heads d ∨ (⟨m+1,d⟩ : Rule) = rule as) : Solves B as := by
  obtain ⟨σ,args,eq⟩ := distinguished (b := layer as) h others
  have p := extract ((layer_run σ as) ▸ (show Conv (run σ (layer as)) target from eq))
  refine ⟨fun i => sub shut (σ (old i)), fun i => close_tree hk (args _), ?_⟩
  intro a mem
  have path := p _ (List.mem_map_of_mem mem)
  have e := conv_substitute (steps_conv path.steps) down
  rw [close_run] at e
  exact e

/-- Supply the n closed witnesses while leaving a,b,x inside the term. -/
theorem supply_closed (t : T n) (built : Built B (close n t)) (σ : V n → T 0)
    (args : ∀ i, Built B (σ i)) : Represents B (sub σ t) := by
  induction n with
  | zero =>
    have e : σ = (fun i => var (id i) : V 0 → T 0) := by funext i; exact Empty.elim i
    rw [e, sub_renaming, ren_id]
    exact ⟨_,built,.refl _⟩
  | succ n ih =>
    let τ : V n → T 0 := fun i => σ (some i)
    obtain ⟨p,h,eq⟩ := ih (lam t) built τ (fun i => args (some i))
    have e : cons (σ none) τ = σ := by funext i; cases i <;> rfl
    have q := Conv.beta t (σ none) τ
    rw [e] at q
    exact ⟨_, .ap h (args none), (Conv.ap eq (.refl _)).trans q⟩

def upOne : V 1 → T 3 := cons x Empty.elim

theorem up_wk (t : T 0) : sub upOne (wk t) = wk (wk (wk t)) := by
  unfold wk
  erw [sub_ren, ren_ren, ren_ren]
  have h : ∀ ρ : V 0 → V 3, (fun i : V 0 => upOne (some i)) = (fun i => var (ρ i)) := by
    intro ρ; funext i; exact Empty.elim i
  erw [← sub_renaming]
  congr 1
  exact h _

theorem give_lift (σ : V n → T 2) : give σ = liftSub σ := by
  funext i
  cases i with
  | none => rfl
  | some i => exact sub_renaming (σ i) (n := 3) some

theorem open_test (σ : V n → T 0) (a : Body (n+1)) :
    run (fun i => liftSub (liftSub σ) (old i)) a = sub upOne (test σ a) := by
  unfold run test
  rw [give_lift,sub_sub]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i => exact (up_wk (σ i)).symm

theorem reveal {as : List (Body (n+1))} (σ : V n → T 0)
    (ok : ∀ a ∈ as, Conv (test σ a) Counts.z) :
    Conv (sub σ (lam (lam (lam (layer as).term)))) S.term := by
  let τ := liftSub (liftSub σ)
  have pass : Pass (as.map (run (fun i => τ (old i)))) := by
    intro t ht
    obtain ⟨a,mem,rfl⟩ := List.mem_map.mp ht
    rw [open_test]
    exact expose_name (conv_substitute (ok a mem) upOne)
  have e := strip_all pass (run τ (core n))
  rw [← layer_run] at e
  unfold run at e
  rw [give_lift] at e
  exact .lam (.lam (.lam e))

theorem write {as : List (Body (n+1))} (hk : K ∈ B) (hj : rule as ∈ B)
    (sat : Solves B as) : Complete B := by
  obtain ⟨σ,args,ok⟩ := sat
  have built : Built B (close n (lam (lam (lam (layer as).term)))) := .atom hj
  obtain ⟨p,tree,eq⟩ := supply_closed _ built σ args
  exact (criterion B).mpr ⟨⟨p,tree,eq.trans (reveal σ ok)⟩, ⟨_,.atom hk,.refl _⟩⟩

theorem guard_iff (B : List Rule) (as : List (Body (n+1))) (hk : K ∈ B) (hj : rule as ∈ B)
    (others : ∀ {m} (d : Body (m+1)), (⟨m+1,d⟩ : Rule) ∈ B →
      Omits d ∨ Heads d ∨ (⟨m+1,d⟩ : Rule) = rule as) :
    Complete B ↔ Solves B as :=
  ⟨fun h => read h hk others, write hk hj⟩

def input (as : List (Body (n+1))) : List Rule := rule as :: Counts.fixed

theorem four_iff (as : List (Body (n+1))) : Complete (input as) ↔ Solves (input as) as := by
  apply guard_iff _ _ (.tail _ (.tail _ (.head _))) (.head _)
  intro m d mem
  cases mem with
  | head => exact .inr (.inr rfl)
  | tail _ h =>
    cases h with
    | head => exact .inr (.inl rfl)
    | tail _ h =>
      cases h with
      | head => exact .inl True.intro
      | tail _ h =>
        cases h with
        | head => exact .inr (.inl rfl)
        | tail _ h => cases h

theorem no_rows : Complete (input ([] : List (Body 1))) := by
  apply (four_iff _).mpr
  exact ⟨Empty.elim, fun i => Empty.elim i, fun _ h => by cases h⟩

theorem bad_application :
    ¬ Complete (input ([.fork (.leaf none) (.leaf none)] : List (Body 1))) := by
  intro h
  obtain ⟨_,_,ok⟩ := (four_iff _).mp h
  have p := expose_name (ok _ (.head _))
  have q : Spine (n := 1) none (Counts.z ⬝ Counts.z) 1 := .push .base
  cases (q.bare p).1

theorem absent : ¬ Complete (input ([.leaf (some none)] : List (Body 2))) := by
  intro h
  obtain ⟨σ,_,ok⟩ := (four_iff _).mp h
  have eq : Conv (wk (σ none)) Counts.z := ok _ (.head _)
  let ρ : V 1 → T 1 := fun _ => Counts.z ⬝ Counts.z
  have e := conv_substitute eq ρ
  rw [Counts.wk0] at e
  have q : Spine (n := 1) none (Counts.z ⬝ Counts.z) 1 := .push .base
  cases (q.bare (expose_name (e.symm.trans eq))).1

/-- The one parameter appears twice. Even J itself may occur in its witness.
Here K I J acts as I. -/
def twice : Body 2 :=
  .fork (.leaf (some none)) (.fork (.leaf (some none)) (.leaf none))

theorem repeat_parameter : Complete (input [twice]) := by
  let j := rule [twice]
  let p := K.term ⬝ Controls.I.term ⬝ j.term
  have tree : Built (input [twice]) p :=
    .ap (.ap (.atom (.tail _ (.tail _ (.head _)))) (.atom (.tail _ (.head _)))) (.atom (.head _))
  have e : Conv (wk p) (wk Controls.I.term) := k_two _ _
  have act (t : T 1) : Conv (wk p ⬝ t) t :=
    (Conv.ap e (.refl t)).trans (Counts.identity t)
  apply (four_iff _).mpr
  refine ⟨fun _ => p, fun _ => tree, fun a mem => ?_⟩
  cases mem with
  | head => exact (act (wk p ⬝ Counts.z)).trans (act Counts.z)
  | tail _ h => cases h

end FrontierResearch.Guard

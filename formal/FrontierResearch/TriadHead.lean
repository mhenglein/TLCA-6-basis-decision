import FrontierResearch.Tests
import FrontierResearch.Amplify

/-! A guard with a fixed six-operand observation and any number of earlier names.
Readback makes no assumption about the arguments supplied to the fixed rule. -/
namespace FrontierResearch.TriadHead
open T Parallel Head Cancel Consume Counts
open Tests (call)
open Force (Passes Erases choose delay)

def earlier (d : Nat) (g : T 0) : T d := call (sub Empty.elim g) var
def generic (d : Nat) (g : T 0) := wk (earlier d g) ⬝ var none

theorem call_tree {f : T n} {σ : V d → T n} (hf : Tree B f) (hs : ∀ i, Tree B (σ i)) :
    Tree B (call f σ) := by
  induction d with
  | zero => exact hf
  | succ d ih => exact .ap (ih (fun i => hs (some i))) (hs none)

theorem applied (g : T 0) (σ : V d → T 1) (h : T 1) :
    sub (cons h σ) (generic d g) = call (wk g) σ ⬝ h := by
  unfold generic earlier wk
  erw [sub, sub_ren, Tests.specialize_call]
  rfl

def probe (d : Nat) (g : T 0) (e : T 1) :=
  call (wk g) (fun _ : V d => z ⬝ z) ⬝ delay e 6

theorem six {g : T 0} {e : T 1} (erase : Erases e) (ok : Conv (probe d g e) z) :
    ∃ t l, Timed (generic d g) t l ∧ Spine (n := d+1) none t 6 := by
  let σ : V (d+1) → T 1 := cons (delay e 6) (fun _ => z ⬝ z)
  have p : Conv (sub σ (generic d g)) z := by
    unfold σ
    rw [applied]
    exact ok
  obtain ⟨u,j,r,path,head,rest⟩ := trace (expose_name p) .base
  cases j with
  | some i =>
    have bad : Spine (n := 1) none (σ (some i)) 1 := .push .base
    have eq := ((head.substitute (σ := σ) bad).bare rest).1
    rw [Nat.add_comm] at eq
    exact (Nat.succ_ne_zero _ eq).elim
  | none =>
    have eq := Force.count_delay e erase (args_sub head σ) (steps_conv rest.steps) .base
    change r = 6 at eq
    cases eq
    obtain ⟨_, timed⟩ := Timed.measure path
    exact ⟨_,_,timed,head⟩

def Act (b : Body (d+1)) (g : T 1) :=
  ∀ (σ : V d → T 1) (h : T 1), Conv (call g σ ⬝ h) (sub (cons h σ) b.term)

def Reads (b : Body (d+1)) (g : T 1) :=
  ∀ i : V d, ∃ r : T 1, (∀ τ, Conv (sub (cons r τ) b.term) (τ i)) ∧
    Conv (call g (choose i) ⬝ r) z

theorem specialize (s : T (d+1)) (W : V d → T d) (σ : V d → T 1) (h : T 1) :
    sub (cons h σ) (sub (liftSub W) s) =
      sub (cons h (fun i => sub σ (W i))) s := by
  rw [sub_sub]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some j =>
    change sub (cons h σ) (wk (W j)) = sub σ (W j)
    unfold wk
    erw [sub_ren]
    rfl

theorem restore {b : Body (d+1)} {g : T 0} (read : Reads b (wk g)) {W : V d → T d}
    (eq : Conv (generic d g) (sub (liftSub W) b.term)) : Act b (wk g) := by
  have action (σ : V d → T 1) (h : T 1) :
      Conv (call (wk g) σ ⬝ h) (sub (cons h (fun i => sub σ (W i))) b.term) := by
    have p := conv_substitute eq (cons h σ)
    rw [applied, specialize] at p
    exact p
  have recover (i : V d) : Path (W i) (var i) := by
    obtain ⟨r,sel,ok⟩ := read i
    have q := (action (choose i) r).symm.trans ok
    exact Force.one_position i (W i) ((sel _).symm.trans q)
  intro σ h
  refine (action σ h).trans (Force.body_ext b ?_)
  intro i
  cases i with
  | none => exact .refl _
  | some j => exact steps_conv ((recover j).substitute σ).steps

/-- With K as the first consumer, the last input is lost. -/
theorem lost (s : T d) {t : T (d+1)}
    (p : Path (wk s) t) (h : Spine (n := d+1) none t 6) : False := by
  have e : sub (fun i : V d => var (n := d+1) (some i)) s = wk s :=
    sub_renaming (n := d+1) _ some
  rw [← e] at p
  obtain ⟨_,i,_,_,a,b⟩ := trace p h
  have old : Spine (n := d+1) (some i) (var (some i)) 0 := .base
  have bad := (same_spine
    (a.substitute (σ := fun i : V d => var (n := d+1) (some i)) old) b h).1
  cases bad

def basis (b : Body (d+1)) (rows : List (Body (n+1))) : List Rule :=
  [Guard.rule (Amplify.seven rows), K, ⟨d+1,b⟩]

theorem guarded {b : Body (d+1)} (shape : Heads b) (rows : List (Body (n+1))) :
    Complete (basis b rows) ↔ Guard.Solves (basis b rows) rows := by
  let bs := Amplify.seven rows
  let B := basis b rows
  have hk : K ∈ B := .tail _ (.head _)
  have hj : Guard.rule bs ∈ B := .head _
  have eq : Guard.Solves B bs ↔ Guard.Solves B rows := by
    have mem (a : Body (n+1)) : a ∈ bs ↔ a ∈ rows := by
      simp only [bs, Amplify.seven, List.mem_flatMap, List.mem_replicate]
      exact ⟨fun ⟨_,h,_,e⟩ => e.symm ▸ h, fun h => ⟨a,h,by decide,rfl⟩⟩
    exact ⟨fun ⟨σ,h,p⟩ => ⟨σ,h,fun a ha => p a ((mem a).mpr ha)⟩,
      fun ⟨σ,h,p⟩ => ⟨σ,h,fun a ha => p a ((mem a).mp ha)⟩⟩
  refine (Guard.guard_iff B bs hk hj ?_).trans eq
  intro m a ha
  rcases List.mem_cons.mp ha with q | q
  · exact .inr (.inr q)
  rcases List.mem_cons.mp q with q | q
  · unfold K at q
    cases q
    exact .inl True.intro
  have e := List.mem_singleton.mp q
  cases e
  exact .inr (.inl shape)

def Checks (b : Body (d+1)) (g : V n) (a : Body (n+1)) (as : List (Body (n+1))) :=
  ∀ σ, Passes σ (a :: as) → Reads b (wk (σ g)) ∧
    ∃ e, Erases e ∧ Guard.test σ a = probe d (σ g) e

/-- If J consumes the final argument, seven repetitions give a new passing
assignment whose generic computation is strictly shorter. -/
theorem force {g : V n} {b : Body (d+1)} {a : Body (n+1)} {as : List (Body (n+1))}
    (tests : Checks b g a as) (sol : Guard.Solves (basis b (a::as)) (a::as)) :
    ∃ σ, Passes σ (a::as) ∧ Act b (wk (σ g)) := by
  have timing {σ : V n → T 0} (pass : Passes σ (a::as)) :
      ∃ t l, Timed (generic d (σ g)) t l ∧ Spine (n := d+1) none t 6 := by
    obtain ⟨e,erase,eq⟩ := (tests σ pass).2
    exact six erase (eq ▸ pass a (.head _))
  obtain ⟨σ,trees,pass⟩ := sol
  obtain ⟨v,l,timed,hd⟩ := timing (σ := σ) pass
  induction l using Nat.strongRecOn generalizing σ v with
  | ind l ih =>
    have tree : Tree (basis b (a::as)) (earlier d (σ g)) :=
      call_tree (from_closed (trees g)) (fun i => .name i)
    obtain ⟨m,u,W,r,mem,args,eq,tail,lt⟩ := Last.first timed hd _ (start tree) rfl
    rcases List.mem_cons.mp mem with idJ | other
    · unfold Guard.rule at idJ
      cases idJ
      let τ := fun i => sub Last.shut (W i)
      let σ' := fun i => τ (Guard.old i)
      have p := tail.subst (liftSub (Last.shut (d := d)))
      rw [Last.close_body] at p
      have fresh : Spine (n := 1) none (liftSub (Last.shut (d := d)) none) 0 := .base
      have shape := hd.substitute (σ := liftSub (Last.shut (d := d))) fresh
      have passed := Amplify.extract τ (a::as) p.path shape
      have ok : Passes σ' (a::as) := fun t mem => steps_conv (passed t mem).steps
      obtain ⟨ρ,e⟩ := Amplify.outer τ a as
      obtain ⟨w,m',q,head⟩ := timing ok
      change Timed (Guard.test τ (Guard.layer (Amplify.seven (a::as)))) _ _ at p
      rw [e] at p
      obtain ⟨erase,_,first⟩ := (tests _ ok).2
      let δ : V (d+1) → T 1 := cons (delay erase 6) (fun _ => z ⬝ z)
      have ee : Guard.test σ' a = sub δ (generic d (σ' g)) := by
        unfold δ
        rw [applied]
        exact first
      change Timed (sub ρ (Guard.test σ' a)) _ _ at p
      rw [ee] at p
      have bound := Timed.bound p shape (q.subst δ)
      have hk : K ∈ basis b (a::as) := .tail _ (.head _)
      have closed : ∀ i, Built (basis b (a::as)) (σ' i) :=
        fun i => Last.closed hk (args _)
      exact ih m' (Nat.lt_of_le_of_lt bound lt) σ' closed ok w q head
    rcases List.mem_cons.mp other with idK | idR
    · unfold K at idK
      cases idK
      exact (lost (W none) tail.path hd).elim
    have e := List.mem_singleton.mp idR
    cases e
    exact ⟨σ,pass,restore (tests _ pass).1 eq⟩

end FrontierResearch.TriadHead

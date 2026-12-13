import FrontierResearch.Last

/-! The six arguments of the distinguished rule. Use the delayed variable
to count its outputs, then read back the five operands of a single use. -/
namespace FrontierResearch.Force
open T Parallel Head Cancel Consume Counts

abbrev i₁ : V 5 := some (some (some (some none)))
abbrev i₂ : V 5 := some (some (some none))
abbrev i₃ : V 5 := some (some none)
abbrev i₄ : V 5 := some none
abbrev i₅ : V 5 := none

def five (g : T n) (σ : V 5 → T n) := g ⬝ σ i₁ ⬝ σ i₂ ⬝ σ i₃ ⬝ σ i₄ ⬝ σ i₅

def pack (t u v w x : T n) : V 5 → T n :=
  cons x (cons w (cons v (cons u (cons t Empty.elim))))

def earlier (g : T 0) := five (sub (n := 5) Empty.elim g) var

def generic (g : T 0) : T 6 := wk (earlier g) ⬝ var none

theorem arguments (g : T 0) (h : Built B g) : Tree B (earlier g) :=
  .ap (.ap (.ap (.ap (.ap (from_closed (d := 5) h) (.name i₁)) (.name i₂))
    (.name i₃)) (.name i₄)) (.name i₅)

theorem closed_sub (g : T 0) (σ : V n → T 1) :
    sub σ (sub (n := n) Empty.elim g) = wk g := by
  unfold wk
  erw [sub_sub, ← sub_renaming g (n := 1) some]
  congr 1
  funext i
  exact Empty.elim i

theorem apply_generic (g : T 0) (σ : V 5 → T 1) (h : T 1) :
    sub (cons h σ) (generic g) = five (wk g) σ ⬝ h := by
  unfold generic wk
  erw [sub, sub_ren]
  unfold earlier five
  simp only [sub,closed_sub]
  rfl

def decideNames : (n : Nat) → DecidableEq (V n)
  | 0 => fun i => Empty.elim i
  | n+1 =>
    letI : DecidableEq (V n) := decideNames n
    inferInstanceAs (DecidableEq (Option (V n)))

instance names (n : Nat) : DecidableEq (V n) := decideNames n

def choose (i : V n) [DecidableEq (V n)] (j : V n) : T 1 :=
  if j = i then z else z ⬝ z

theorem one_position [DecidableEq (V n)] (i : V n) (s : T n)
    (ok : Conv (sub (choose i) s) z) : Path s (var i) := by
  obtain ⟨u,j,r,steps,head,rest⟩ := trace (expose_name ok) .base
  by_cases e : j = i
  · subst j
    have p : Spine (n := 1) none (choose i i) 0 := by
      rw [choose,if_pos rfl]
      exact .base
    have eq := ((head.substitute (σ := choose i) p).bare rest).1
    rw [Nat.zero_add] at eq
    cases eq
    cases head
    exact steps
  · have p : Spine (n := 1) none (choose i j) 1 := by
      rw [choose,if_neg e]
      exact .push .base
    have bad := ((head.substitute (σ := choose i) p).bare rest).1
    rw [Nat.add_comm] at bad
    exact (Nat.succ_ne_zero _ bad).elim

def delay (e : T 1) : Nat → T 1
  | 0 => z
  | n+1 => e ⬝ delay e n

def Erases (e : T 1) := ∀ a b, Conv (e ⬝ a ⬝ b) a

theorem first_arg {u t : T 1} (p : Args u t (n+1)) : ∃ a, Args (u ⬝ a) t n := by
  induction n generalizing t with
  | zero =>
    cases p with
    | snoc q => cases q; exact ⟨_,.nil⟩
  | succ n ih =>
    cases p with
    | snoc q =>
      obtain ⟨_,r⟩ := ih q
      exact ⟨_,.snoc r⟩

theorem base_change {u t v : T 1} (p : Args u t n) (c : Conv u v) :
    ∃ w, Args v w n ∧ Conv t w := by
  induction p with
  | nil => exact ⟨_,.nil,c⟩
  | snoc _ ih =>
    obtain ⟨_,r,q⟩ := ih
    exact ⟨_,.snoc r,.ap q (.refl _)⟩

theorem count_delay (e : T 1) (erase : Erases e) {t v : T 1}
    (p : Args (delay e n) t m) (c : Conv t v) (h : Spine (n := 1) none v r) :
    m = n + r := by
  induction n generalizing t v m r with
  | zero =>
    have g : Spine (n := 1) none t m := by
      clear c
      induction p with
      | nil => exact .base
      | snoc _ ih => exact .push ih
    obtain ⟨_,path,shape⟩ := expose c h
    rw [Nat.zero_add]
    exact (same_spine g path shape).2
  | succ n ih =>
    cases m with
    | zero =>
      cases p
      have q : Conv (delay e n) (v ⬝ z) :=
        (erase (delay e n) z).symm.trans (.ap c (.refl z))
      have bad := ih .nil q (.push h)
      omega
    | succ m =>
      obtain ⟨a,q⟩ := first_arg p
      obtain ⟨w,args,cv⟩ := base_change q (erase _ a)
      have size := ih args (cv.symm.trans c) h
      omega

def probe (g : T 0) (e : T 1) := five (wk g) (fun _ => z ⬝ z) ⬝ delay e 6

theorem six {g : T 0} {e : T 1} (erase : Erases e) (ok : Conv (probe g e) z) :
    ∃ t l, Timed (generic g) t l ∧ Spine (n := 6) none t 6 := by
  let σ : V 6 → T 1 := cons (delay e 6) (fun _ => z ⬝ z)
  have p : Conv (sub σ (generic g)) z := by
    unfold σ
    rw [apply_generic]
    exact ok
  obtain ⟨u,j,r,path,head,rest⟩ := trace (expose_name p) .base
  cases j with
  | some i =>
    have bad : Spine (n := 1) none (σ (some i)) 1 := .push .base
    have eq := ((head.substitute (σ := σ) bad).bare rest).1
    rw [Nat.add_comm] at eq
    exact (Nat.succ_ne_zero _ eq).elim
  | none =>
    have eq := count_delay e erase (args_sub head σ) (steps_conv rest.steps) .base
    change r = 6 at eq
    cases eq
    obtain ⟨_, timed⟩ := Timed.measure path
    exact ⟨_,_,timed,head⟩

/-- The rule sends the chosen program and all five original operands. -/
def program (t u v w x : Body 6) := Body.fork
  (.fork (.fork (.fork t (.fork w x)) (.fork (.fork v w) x)) w)
  (.fork (.fork (.fork (.fork v x) u) (.fork (.fork w x) u)) u)

def old (i : V 5) : Body 6 := .leaf (some i)

def payload := program (old i₁) (old i₂) (old i₃) (old i₄) (old i₅)

def body : Body 6 := .fork (.fork (.fork (.fork (.fork
  (.fork (.leaf none) payload) (old i₁)) (old i₂)) (old i₃)) (old i₄)) (old i₅)

def rule : Rule := ⟨6,body⟩

def Act (g : T 1) :=
  ∀ (σ : V 5 → T 1) (h : T 1), Conv (five g σ ⬝ h) (sub (cons h σ) body.term)

def Reads (g : T 1) :=
  ∀ i : V 5, ∃ r : T 1, (∀ a σ, Conv (five (r ⬝ a) σ) (σ i)) ∧
    Conv (five g (choose i) ⬝ r) z

theorem body_ext (a : Body n) {σ τ : V n → T m} (e : ∀ i, Conv (σ i) (τ i)) :
    Conv (sub σ a.term) (sub τ a.term) := by
  induction a with
  | leaf i => exact e i
  | fork _ _ f v => exact .ap f v

theorem specialize (s : T 6) (W : V 5 → T 5) (σ : V 5 → T 1) (h : T 1) :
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

/-- Keep W fixed across all five readbacks. Only h is supplied after W. -/
theorem restore {g : T 0} (read : Reads (wk g)) {W : V 5 → T 5}
    (eq : Conv (generic g) (sub (liftSub W) body.term)) : Act (wk g) := by
  have applied (σ : V 5 → T 1) (h : T 1) :
      Conv (five (wk g) σ ⬝ h) (sub (cons h (fun i => sub σ (W i))) body.term) := by
    have p := conv_substitute eq (cons h σ)
    rw [apply_generic, specialize] at p
    exact p
  have recover (i : V 5) : Path (W i) (var i) := by
    obtain ⟨r,sel,ok⟩ := read i
    let τ := fun j => sub (choose i) (W j)
    have q := (applied (choose i) r).symm.trans ok
    change Conv (five (r ⬝ sub (cons r τ) payload.term) τ) z at q
    exact one_position i (W i) ((sel _ τ).symm.trans q)
  intro σ h
  refine (applied σ h).trans (body_ext body ?_)
  intro i
  cases i with
  | none => exact .refl _
  | some j => exact steps_conv ((recover j).substitute σ).steps

theorem leaf_impossible (i : V (n+1)) (σ : V n → T 5)
    {t : T 6} (p : Path (sub (liftSub σ) (var i)) t) (h : Spine (n := 6) none t 6) :
    False := by
  cases i with
  | none =>
    have zero : Spine (n := 6) none (sub (liftSub σ) (var none)) 0 := .base
    cases (same_spine zero p h).2
  | some j =>
    change Path (wk (σ j)) t at p
    have e : sub (fun i : V 5 => var (n := 6) (some i)) (σ j) = wk (σ j) :=
      sub_renaming (n := 6) _ some
    rw [← e] at p
    obtain ⟨_,i,_,_,a,b⟩ := trace p h
    have oldHead : Spine (n := 6) (some i) (var (some i)) 0 := .base
    have q := a.substitute (σ := fun i : V 5 => var (n := 6) (some i)) oldHead
    cases (same_spine q b h).1

/-- The leading test is the length probe. Its closed instance need not
use the literal K, only a term that satisfies the indicated equation. -/
def Passes (σ : V n → T 0) (as : List (Body (n+1))) :=
  ∀ a ∈ as, Conv (Guard.test σ a) z

def Checks (g : V n) (a : Body (n+1)) (as : List (Body (n+1))) :=
  ∀ σ, Passes σ (a::as) → Reads (wk (σ g)) ∧
    ∃ e, Erases e ∧ Guard.test σ a = probe (σ g) e

/-- Contract of the repeated list. In the concrete construction each
original test is repeated seven times in succession. -/
def Barrier (a : Body (n+1)) (as bs : List (Body (n+1))) :=
  ∀ (σ : V (n+2) → T 0) (v : T 1),
    Path (Guard.test σ (Guard.layer bs)) v → Spine (n := 1) none v 6 →
    Passes (fun i => σ (Guard.old i)) (a::as) ∧
    ∃ ρ : V 1 → T 1, Guard.test σ (Guard.layer bs) =
      sub ρ (Guard.test (fun i => σ (Guard.old i)) a)

def Members (B : List Rule) (bs : List (Body (n+1))) :=
  ∀ {m} (d : Body (m+1)), (⟨m+1,d⟩ : Rule) ∈ B →
    (∃ i, d = .leaf i) ∨ (⟨m+1,d⟩ : Rule) = rule ∨
    (⟨m+1,d⟩ : Rule) = Guard.rule bs

theorem generic_time {g : V n} {a : Body (n+1)} {as : List (Body (n+1))}
    (tests : Checks g a as) {σ : V n → T 0} (pass : Passes σ (a::as)) :
    ∃ t l, Timed (generic (σ g)) t l ∧ Spine (n := 6) none t 6 := by
  obtain ⟨e, erase, eq⟩ := (tests σ pass).2
  apply six erase
  rw [← eq]
  exact pass a (.head _)

/-- The new length bound uses only the first outer copy. -/
theorem probe_time {g : V n} {a : Body (n+1)} {as : List (Body (n+1))}
    (tests : Checks g a as) {σ : V n → T 0} (pass : Passes σ (a::as))
    {ρ : V 1 → T 1} {v : T 1} (p : Timed (sub ρ (Guard.test σ a)) v l)
    (h : Spine (n := 1) none v 6) {t : T 6} (q : Timed (generic (σ g)) t r) : r ≤ l := by
  obtain ⟨e, _, eq⟩ := (tests σ pass).2
  let τ : V 6 → T 1 := cons (delay e 6) (fun _ => z ⬝ z)
  have ee : Guard.test σ a = sub τ (generic (σ g)) := by
    unfold τ
    rw [apply_generic]
    exact eq
  rw [ee] at p
  exact Timed.bound p h (q.subst τ)

theorem force {g : V n} {a : Body (n+1)} {as bs : List (Body (n+1))}
    (hk : K ∈ B) (members : Members B bs)
    (tests : Checks g a as) (barrier : Barrier a as bs) (sol : Guard.Solves B (a::as)) :
    ∃ σ, Passes σ (a::as) ∧ Act (wk (σ g)) := by
  obtain ⟨σ,trees,pass⟩ := sol
  obtain ⟨v,l,timed,hd⟩ := generic_time tests (σ := σ) pass
  induction l using Nat.strongRecOn generalizing σ v with
  | ind l ih =>
    obtain ⟨m,d,W,r,mem,args,eq,tail,lt⟩ :=
      Last.first timed hd _ (start (arguments _ (trees g))) rfl
    rcases members d mem with ⟨i,rfl⟩ | idR | idJ
    · exact (leaf_impossible i W tail.path hd).elim
    · unfold rule at idR
      cases idR
      exact ⟨σ,pass,restore (tests _ pass).1 eq⟩
    · unfold Guard.rule at idJ
      cases idJ
      let τ := fun i => sub Last.shut (W i)
      let σ' := fun i => τ (Guard.old i)
      have p := tail.subst (liftSub (Last.shut (d := 5)))
      rw [Last.close_body] at p
      have fresh : Spine (n := 1) none (liftSub (Last.shut (d := 5)) none) 0 := .base
      have shape := hd.substitute (σ := liftSub (Last.shut (d := 5))) fresh
      obtain ⟨ok,ρ,e⟩ := barrier τ _ p.path shape
      obtain ⟨w,m',q,head⟩ := generic_time tests ok
      change Timed (Guard.test τ (Guard.layer bs)) _ _ at p
      rw [e] at p
      have bound := probe_time tests ok p shape q
      have closed : ∀ i, Built B (σ' i) := fun i => Last.closed hk (args _)
      exact ih m' (Nat.lt_of_le_of_lt bound lt) σ' closed ok w q head

end FrontierResearch.Force

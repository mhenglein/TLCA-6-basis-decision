import FrontierResearch.PackedSwitch

/-! The generic operation is a tree on two fresh names, including both
uses of the supplied G. No representation of an abstraction is assumed. -/
namespace FrontierResearch.PackedProbe
open T Parallel Head Cancel Consume Counts
open TriadRows (Row Env e g gr kr bad hole checkK delayed indexRow H)
open Force (Passes Erases choose delay)
open PackedSwitch (args)

def call {α} (ap : α → α → α) (k r a b h : α) :=
  ap (ap (ap r (ap (ap r k) a)) b) h

def leading := call Body.fork kr gr bad bad (delayed 6)
def copy1 := call Body.fork kr gr hole bad (indexRow 1)
def copy2 := call Body.fork kr gr bad hole (indexRow 2)
def before := [leading,checkK,copy1,copy2]
def rest (a : Row) := [checkK,copy1,copy2,a]
def rows (a : Row) := leading :: rest a
def j (a : Row) := Guard.layer (Amplify.seven (rows a))
def checker (a : Row) := RankPack.replace RankPack.tab (j a)

theorem erase {a : Row} {σ : Env} (ok : Passes σ (rows a)) : Erases (H σ) := by
  have p := (Tests.check_proj (σ e) Tests.fst₂).mp (ok checkK (.tail _ (.head _)))
  intro x y
  exact p (args x y)

def earlier (σ : Env) : T 2 :=
  let r := sub Empty.elim (σ g)
  r ⬝ (r ⬝ sub Empty.elim (σ e) ⬝ var e) ⬝ var g

def generic (σ : Env) := wk (earlier σ) ⬝ var none

theorem tree {B : List Rule} {σ : Env} (built : ∀ i, Built B (σ i)) : Tree B (earlier σ) :=
  .ap (.ap (from_closed (built g)) (.ap (.ap (from_closed (built g))
    (from_closed (built e))) (.name _))) (.name _)

theorem applied (σ : Env) (τ : V 2 → T 1) (h : T 1) :
    sub (cons h τ) (generic σ) = call T.ap (H σ) (wk (σ g)) (τ e) (τ g) h := by
  unfold generic wk
  erw [sub,sub_ren]
  change sub τ (earlier σ) ⬝ h = _
  unfold earlier
  simp only [sub,Force.closed_sub]
  rfl

def probe (σ : Env) : V 3 → T 1 := cons (delay (H σ) 6) (fun _ => z ⬝ z)

theorem instance_eq (σ : Env) :
    Guard.test σ leading = sub (probe σ) (generic σ) := by
  rw [probe,applied]
  rfl

theorem six {σ' : Env} {a : Row} (ok : Passes σ' (rows a)) :
    ∃ t l, Timed (generic σ') t l ∧ Spine (n := 3) none t 6 := by
  let σ := probe σ'
  have p : Conv (sub σ (generic σ')) z := (instance_eq σ') ▸ ok leading (.head _)
  have erase := erase ok
  obtain ⟨u,j,r,path,head,rest⟩ := trace (expose_name p) .base
  cases j with
  | some i =>
    have bad : Spine (n := 1) none (σ (some i)) 1 := .push .base
    have eq := ((head.substitute (σ := σ) bad).bare rest).1
    rw [Nat.add_comm] at eq
    exact (Nat.succ_ne_zero _ eq).elim
  | none =>
    have eq := Force.count_delay (H σ') erase (args_sub head σ) (steps_conv rest.steps) .base
    change r = 6 at eq
    cases eq
    obtain ⟨_, timed⟩ := Timed.measure path
    exact ⟨_,_,timed,head⟩

def Reads (r : Row) (σ : Env) :=
  ∀ i : V 2, ∃ h : T 1, (∀ τ, Conv (sub (cons h τ) r.term) (τ i)) ∧
    Conv (call T.ap (H σ) (wk (σ g)) (choose i e) (choose i g) h) z

def Acts (r : Row) (σ : Env) :=
  ∀ a b h : T 1, Conv (call T.ap (H σ) (wk (σ g)) a b h) (sub (cons h (args a b)) r.term)

theorem restore_eq {r : Row} {σ : Env} (read : Reads r σ) {W : V 2 → T 2}
    (eq : Conv (generic σ) (sub (liftSub W) r.term)) : Conv (generic σ) r.term := by
  have action (τ : V 2 → T 1) (h : T 1) :
      Conv (call T.ap (H σ) (wk (σ g)) (τ e) (τ g) h)
        (sub (cons h (fun i => sub τ (W i))) r.term) := by
    have p := conv_substitute eq (cons h τ)
    rw [applied, TriadHead.specialize] at p
    exact p
  have recover (i : V 2) : Path (W i) (var i) := by
    obtain ⟨h,sel,ok⟩ := read i
    have q := (action (choose i) h).symm.trans ok
    exact Force.one_position i (W i) ((sel _).symm.trans q)
  have e : sub (fun i : V 3 => var (id i)) r.term = r.term := by rw [sub_renaming,ren_id]
  have idconv : Conv (sub (fun i : V 3 => var (id i)) r.term) r.term := by rw [e]; exact .refl _
  refine eq.trans ((Force.body_ext r ?_).trans idconv)
  intro i
  cases i with
  | none => exact .refl _
  | some j =>
    have h := (recover j).substitute (fun i : V 2 => var (n := 3) (some i))
    erw [sub_renaming (W j) (n := 3) some] at h
    exact steps_conv h.steps

theorem realize {r : Row} {σ : Env} (eq : Conv (generic σ) r.term) : Acts r σ := by
  intro a b h
  have p := conv_substitute eq (cons h (args a b))
  rw [applied] at p
  exact p

theorem restore {r : Row} {σ : Env} (read : Reads r σ) {W : V 2 → T 2}
    (eq : Conv (generic σ) (sub (liftSub W) r.term)) : Acts r σ :=
  realize (restore_eq read eq)

end FrontierResearch.PackedProbe

import FrontierResearch.Timed

/-! Taking the last variable, including the remaining cost and head result.
The other names are arbitrary. All supplied operands are genuine trees. -/
namespace FrontierResearch.Last
open T Parallel Head Cancel Consume

def Outcome (B : List Rule) (s t : T (d+1)) (l : Nat) :=
  ∃ (n : Nat) (b : Body (n+1)) (σ : V n → T d) (m : Nat),
    (⟨n+1,b⟩ : Rule) ∈ B ∧ (∀ i, Tree B (σ i)) ∧
    Conv s (sub (liftSub σ) b.term) ∧
    Timed (sub (liftSub σ) b.term) t m ∧ m < l

theorem final_move (b : T (n+1)) (σ : V n → T d) :
    Move (wk (sub σ (lam b)) ⬝ var none) (sub (liftSub σ) b) := by
  unfold wk
  erw [ren_sub]
  have q := Move.beta (sub (liftSub (fun i => ren (n := d+1) some (σ i))) b)
      (var none : T (d+1))
  rw [plug_sub] at q
  exact q

theorem first {s t : T (d+1)} (p : Timed s t l)
    (h : Spine (n := d+1) none t count) :
    ∀ a : T d, Running B a → s = wk a ⬝ var none → Outcome B s t l := by
  induction p with
  | done =>
    intro a _ e
    subst_vars
    cases h with
    | push head =>
      have renamed : sub (fun i : V d => var (n := d+1) (some i)) a = wk a :=
        sub_renaming (n := d+1) a some
      rw [← renamed] at head
      obtain ⟨_, j, r, _, g, rest⟩ := trace (Path.refl _) head
      have old : Spine (n := d+1) (some j) (var (some j)) 0 := .base
      cases (same_spine (g.substitute (σ := fun i : V d => var (n := d+1) (some i)) old)
        rest head).1
  | @next s u t l step tail ih =>
    intro a run eq
    subst s
    rcases cases_head a with ⟨v, move⟩ | ⟨b, rfl⟩ | ⟨i, k, head⟩
    · have e := move.substitute (fun i => var (n := d+1) (some i))
      erw [sub_renaming (n := d+1) a some, sub_renaming (n := d+1) v some] at e
      obtain ⟨n,b,σ,m,mem,args,c,rem,lt⟩ :=
        ih h v (advance move run) (step.unique (.left e))
      exact ⟨n,b,σ,m,mem,args,(step_conv step.step).trans c,rem,Nat.lt_succ_of_lt lt⟩
    · cases run with
      | @head n body σ raw args =>
        have e := final_move body σ
        cases step.unique e
        cases raw with
        | body b mem =>
          exact ⟨_,b,σ,l,mem,args,step_conv step.step,tail,Nat.lt_succ_self _⟩
        | binder _ =>
          cases tail with
          | done => cases h
          | next m _ => cases m
    · have old : Spine (n := d+1) (some i) (var (some i)) 0 := .base
      have g := head.substitute (σ := fun i : V d => var (n := d+1) (some i)) old
      erw [sub_renaming (n := d+1) a some] at g
      exact ((Spine.push g).stuck step).elim

/-- Close all older names using K and keep the new one free. -/
def shut : V d → T 0 := fun _ => K.term

theorem closed (hk : K ∈ B) {t : T d} (h : Tree B t) : Built B (sub shut t) := by
  induction h with
  | name => exact .atom hk
  | ap _ _ f a => exact .ap f a
  | @atom r mem =>
    erw [sub_sub]
    have e : (fun i : V 0 => sub (shut (d := d)) (Empty.elim i)) = @var 0 := by
      funext i
      exact Empty.elim i
    rw [e]
    have q := sub_renaming r.term id
    rw [ren_id] at q
    exact q.symm ▸ Built.atom mem

theorem close_body (σ : V n → T d) (b : Body (n+1)) :
    sub (liftSub shut) (sub (liftSub σ) b.term) =
    Guard.test (fun i => sub shut (σ i)) b := by
  unfold Guard.test
  rw [sub_sub]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i =>
    change sub (liftSub shut) (wk (σ i)) = wk (sub shut (σ i))
    unfold wk
    erw [sub_ren, ren_sub]
    rfl

end FrontierResearch.Last

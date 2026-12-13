import FrontierResearch.PackedCode

/-! The literal input tree. We record its action under the final binder
and at a single call. The two branches use different first arguments. -/
namespace FrontierResearch.PackedSwitch
open T Parallel PackedCode
open TriadRows (Row gr kr hole g e)
def args (a b : T n) : V 2 → T n := cons b (cons a Empty.elim)
open RankPack (replace)
open PairBuild (combined sel nest)

def sw : Row := switch Body.fork kr
def A : Row := decode Body.fork kr

def row (a b h : Row) : V 3 → Row
  | none => h
  | some none => b
  | some (some none) => a

def slots (a b h : T n) := cons h (args a b)

def p (r : Row) := replace (row A gr hole) r

def inner (p : Row) : Nat → Row
  | 0 => hole
  | i+1 => .fork (.fork (.fork sw (.fork sw p)) (inner p i)) sw

def put (r : Row) := row (Body.fork kr kr) gr (inner (p r) 7)

def body (r j : Row) : Row :=
  .fork (.fork (.fork sw (.fork sw (p r))) (replace (put r) j)) sw

def input (r j : Row) : List Rule := [⟨3,body r j⟩,K]
def u (r j : Row) (n : Nat) := sub (n := n) Empty.elim (Rule.term ⟨3,body r j⟩)

theorem use_replace (s : V m → Body d) (b : Body m) (σ : V d → T n) :
    sub σ (replace s b).term = sub (fun i => sub σ (s i).term) b.term := by
  induction b with
  | leaf => rfl
  | fork a b ha hb => rw [replace,Body.term,Body.term,sub,sub,ha,hb]

def leftArgs (t b : T n) := args (decode T.ap t) b
def rightArgs (t b : T n) := args (t ⬝ t) b
def branch (r : Row) (t b h : T n) := sub (cons h (leftArgs t b)) r.term

theorem act (r j : Row) (t b h : T n) :
    sub (slots t b h) (body r j).term =
    sel (switch T.ap t) (branch r t b h)
      (sub (cons (nest (switch T.ap t) (branch r t b h) h 7) (rightArgs t b)) j.term) := by
  have a : sub (slots t b h) (p r).term = branch r t b h := by
    rw [p,use_replace,branch]
    apply congrArg (fun σ => sub σ r.term)
    funext i
    match i with
    | none | some none | some (some none) => rfl
  have d (i : Nat) : sub (slots t b h) (inner (p r) i).term =
      nest (switch T.ap t) (branch r t b h) h i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change sel (switch T.ap t) (sub (slots t b h) (p r).term)
        (sub (slots t b h) (inner (p r) i).term) = _
      rw [a,ih,nest]
  have c : sub (slots t b h) (replace (put r) j).term =
      sub (cons (nest (switch T.ap t) (branch r t b h) h 7) (rightArgs t b)) j.term := by
    rw [use_replace]
    apply congrArg (fun σ => sub σ j.term)
    funext i
    match i with
    | none => exact d 7
    | some none | some (some none) => rfl
  change sel (switch T.ap t) (sub (slots t b h) (p r).term)
    (sub (slots t b h) (replace (put r) j).term) = _
  rw [a,c]

theorem lifted {σ : V 2 → T n} : liftSub σ = slots (wk (σ e)) (wk (σ g)) (var none) := by
  funext i
  match i with
  | none | some none | some (some none) => rfl

theorem run (r j : Row) (W : V 2 → T n) :
    sub (liftSub W) (body r j).term =
    combined (switch T.ap (W e)) (sub (liftSub (leftArgs (W e) (W g))) r.term)
      (sub (liftSub (rightArgs (W e) (W g))) j.term) := by
  have q : branch r (wk (W e)) (wk (W g)) (var none) =
      sub (liftSub (leftArgs (W e) (W g))) r.term := by
    unfold branch
    apply congrArg (fun σ => sub σ r.term)
    funext i
    match i with
    | none | some none | some (some none) => rfl
  rw [lifted,act,combined,sub_sub,← q]
  apply congrArg (sel (switch T.ap (wk (W e))) (branch r (wk (W e)) (wk (W g)) (var none)))
  apply congrArg (fun σ => sub σ j.term)
  funext i
  cases i with
  | none => rfl
  | some i =>
    cases i with
    | none => exact (PairBuild.preserve_old _ (W g)).symm
    | some i =>
      match i with
      | none => exact (PairBuild.preserve_old _ (W e ⬝ W e)).symm

theorem fire (r j : Row) (t b h : T n) (ok : Conv (switch T.ap t) k) :
    Conv (u r j n ⬝ t ⬝ b ⬝ h) (branch r t b h) := by
  refine (Conv.ap (RankPack.two (body r j).term t b) (.refl h)).trans ?_
  refine (Conv.beta (body r j).term h (args t b)).trans ?_
  change Conv (sub (slots t b h) (body r j).term) _
  rw [act]
  exact left ok _ _

theorem check (r j : Row) (b : T n) :
    Conv (u r j n ⬝ (k ⬝ k) ⬝ b) (sub (args k b) (lam j.term)) := by
  refine (RankPack.two (body r j).term (k ⬝ k) b).trans ?_
  rw [sub,sub,run,combined]
  apply Conv.lam
  refine (right onKK _ _).trans ?_
  rw [sub_sub]
  apply Force.body_ext
  intro i
  match i with
  | none => exact strip onKK _ _ _
  | some none =>
    erw [PairBuild.preserve_old _ b]
    exact .refl _
  | some (some none) =>
    erw [PairBuild.preserve_old _ ((k ⬝ k) ⬝ (k ⬝ k) : T n)]
    exact k_two k _

end FrontierResearch.PackedSwitch

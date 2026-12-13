import FrontierResearch.RankRows
import FrontierResearch.RankOpen

/-! Transform a five-argument checker into a ternary rule by supplying four
earlier arguments from two names. The only free occurrences of the last
name are the old holes. -/
namespace FrontierResearch.RankPack
open T Parallel Consume Cancel
open TriadRows (Row g e kr gr)
open RankRows (j)
open RankMachine (R)

def field {α} (ap : α → α → α) (k c : α) : V 4 → α :=
  let l := ap k k
  let r := ap k l
  let d := ap c r
  fun i => match i with
  | none => ap d r
  | some none => ap d l
  | some (some none) => ap c l
  | some (some (some none)) => k

def replace (σ : V m → Body n) : Body m → Body n
  | .leaf i => σ i
  | .fork s t => .fork (replace σ s) (replace σ t)

def tab : V 5 → Body 3
  | none => .leaf none
  | some i => field Body.fork kr gr i

def body (a : Row) := replace tab (j a)
def J (a : Row) : Rule := ⟨3,body a⟩
def input (a : Row) := [J a,K,R]
def fields (σ : V 2 → T n) := field T.ap (σ e) (σ g)

theorem tree {σ : V 2 → T n} (h : ∀ i, Tree B (σ i)) (i : V 4) :
    Tree B (fields σ i) := by
  have l := Tree.ap (h e) (h e)
  have r := Tree.ap (h e) l
  have d := Tree.ap (h g) r
  match i with
  | none => exact .ap d r
  | some none => exact .ap d l
  | some (some none) => exact .ap (h g) l
  | some (some (some none)) => exact h e

theorem packed (σ : V 2 → T n) (u : Body 5) :
    sub (liftSub σ) (replace tab u).term = sub (liftSub (fields σ)) u.term := by
  induction u with
  | leaf i =>
    match i with
    | none | some none | some (some none) | some (some (some none))
    | some (some (some (some none))) => rfl
  | fork a b ha hb => rw [replace,Body.term,Body.term,sub,sub,ha,hb]

theorem hasK (a : Row) : K ∈ input a := .tail _ (.head _)

abbrev r (n : Nat) := sub (n := n) Empty.elim R.term

def pack (f u : T n) : V 2 → T n :=
  cons (r n ⬝ r n ⬝ (r n ⬝ f ⬝ u)) (cons k Empty.elim)

theorem two (t : T 3) (p q : T n) :
    Conv (sub Empty.elim (lam (lam (lam t))) ⬝ p ⬝ q)
      (sub (cons q (cons p Empty.elim)) (lam t)) :=
  (Conv.ap (Conv.beta (lam (lam t)) p Empty.elim) (.refl _)).trans
    (Conv.beta (lam t) q (cons p Empty.elim))

theorem pair (u v h : T n) :
    Conv (r n ⬝ u ⬝ v ⬝ h)
      (RankMachine.program T.ap u v h) :=
  (Conv.ap (two RankMachine.body.term u v) (.refl h)).trans
    (Conv.beta RankMachine.body.term h (cons v (cons u Empty.elim)))

theorem left (a b c d e : T n) :
    Conv (RankMachine.choice T.ap (k ⬝ k) a b c d e) b := by
  let s : T n := k ⬝ k
  let v := s ⬝ s
  let y := v ⬝ (v ⬝ (v ⬝ b))
  let t := s ⬝ (s ⬝ (s ⬝ (s ⬝ a)))
  let w := s ⬝ s ⬝ s
  let z := w ⬝ (w ⬝ c)
  let o := (w ⬝ s) ⬝ d
  have first : Conv (s ⬝ t ⬝ y ⬝ z) y :=
    (.trans (.ap (.ap (k_two k t) (.refl _)) (.refl _)) (k_two _ _))
  have eat (p q : T n) : Conv (v ⬝ p ⬝ q) p :=
    (.trans (.ap (.ap (k_two k s) (.refl _)) (.refl _)) (k_two _ _))
  exact (Conv.ap (.ap (.ap first (.refl o)) (.refl e)) (.refl s)).trans
    ((Conv.ap (.ap (eat (v ⬝ (v ⬝ b)) o) (.refl e)) (.refl s)).trans
      ((Conv.ap (eat (v ⬝ b) e) (.refl s)).trans (eat b s)))

theorem right (a b c d e : T n) :
    Conv (RankMachine.choice T.ap (k ⬝ (k ⬝ k)) a b c d e) c := by
  let s : T n := k ⬝ (k ⬝ k)
  let u := s ⬝ s
  let v := s ⬝ s ⬝ s
  let t := s ⬝ (s ⬝ (s ⬝ (s ⬝ a)))
  let y := u ⬝ (u ⬝ (u ⬝ b))
  let z := v ⬝ (v ⬝ c)
  let o := (v ⬝ s) ⬝ d
  have get (p q r w : T n) : Conv (s ⬝ p ⬝ q ⬝ r ⬝ w) r :=
    (Conv.ap (.ap (.ap (k_two (k ⬝ k) p) (.refl q)) (.refl r)) (.refl w)).trans
      ((Conv.ap (.ap (k_two k q) (.refl r)) (.refl w)).trans (k_two r w))
  exact (Conv.ap (.ap (get t y z o) (.refl e)) (.refl s)).trans
    ((Conv.ap (get s s (v ⬝ c) e) (.refl s)).trans (get s s c s))

theorem left_pair (a b : T n) : Conv (r n ⬝ a ⬝ b ⬝ (k ⬝ k)) a :=
  (pair a b (k ⬝ k)).trans (left _ _ _ _ _)

theorem right_pair (a b : T n) : Conv (r n ⬝ a ⬝ b ⬝ (k ⬝ (k ⬝ k))) b :=
  (pair a b (k ⬝ (k ⬝ k))).trans (right _ _ _ _ _)

theorem values (f u : T n) (i : V 4) :
    Conv (fields (pack f u) i) (cons u (cons f (cons (r n) (cons k Empty.elim))) i) := by
  have d := right_pair (r n) (r n ⬝ f ⬝ u)
  match i with
  | none => exact (Conv.ap d (.refl _)).trans (right_pair f u)
  | some none => exact (Conv.ap d (.refl _)).trans (left_pair f u)
  | some (some none) => exact left_pair _ _
  | some (some (some none)) => exact .refl _

theorem unpack (f u : T n) (a : Row) :
    Conv (sub (pack f u) (lam (body a).term))
      (sub (cons u (cons f (cons (r n) (cons k Empty.elim)))) (lam (j a).term)) := by
  rw [sub,sub,body,packed]
  refine .lam (Force.body_ext _ ?_)
  intro i
  cases i with
  | none => exact .refl _
  | some i =>
    have h := conv_substitute (values f u i) (fun i : V n => var (n := n+1) (some i))
    erw [sub_renaming (n := n+1) _ some,sub_renaming (n := n+1) _ some] at h
    exact h

theorem ready {a : Row}
    (eq : Conv (sub RankRows.lit (lam (lam (lam (j a).term)))) S.term) :
    Complete (input a) := by
  apply RankOpen.enough (hasK a)
  intro n f u bf bu
  have Rtree : Tree (input a) (r n) := .atom (.tail _ (.tail _ (.head _)))
  have Jtree : Tree (input a) (sub (n := n) Empty.elim (J a).term) := .atom (.head _)
  let p := r n ⬝ r n ⬝ (r n ⬝ f ⬝ u)
  have pt : Tree (input a) p := .ap (.ap Rtree Rtree) (.ap (.ap Rtree bf) bu)
  refine ⟨_,.ap (.ap Jtree (.atom (hasK a))) pt,
    (two (body a).term k p).trans ((unpack f u a).trans ?_)⟩
  have lift := conv_substitute eq (n := n) Empty.elim
  erw [sub_sub] at lift
  have e : (fun i => sub (n := n) Empty.elim (RankRows.lit i)) =
      cons (r n) (cons k Empty.elim) := by
    funext i
    match i with
    | none | some none => rfl
  rw [e] at lift
  let σ : V 2 → T n := cons (r n) (cons k Empty.elim)
  let t := lam (j a).term
  have expose := (Conv.ap (Conv.beta (lam t) f σ) (.refl u)).trans
    (Conv.beta t u (cons f σ))
  exact expose.symm.trans ((Conv.ap (.ap lift (.refl f)) (.refl u)).trans (s_two f u))

end FrontierResearch.RankPack

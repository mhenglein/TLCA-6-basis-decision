import FrontierResearch.SingleShift

/-! Earlier repetition. U t b x = b {t}^m (t^j x) t, with the first
binder repeated. Padding cancels the first m copies at the outer call.
Inner uses of U must still account for all m arguments. -/
namespace FrontierResearch.SingleSeries
open T SingleWire
open SinglePower (times)
open SingleIterate (next)
open TriadRows (Row kr gr hole)
open LastBlock (basis)

def rule (m j : Nat) : Row :=
  .fork (.fork (next gr kr Body.fork m) (times Body.fork kr hole j)) kr

def iter (p x : T n) := times T.ap p x
def list (p x : T n) := next p x T.ap
def pad (d : Nat) (x : T n) := iter k x d

theorem iter_zero (p x : T n) : iter p x 0 = x := rfl
theorem iter_succ (p x : T n) (i : Nat) :
    iter p x (i+1) = p ⬝ iter p x i := rfl

theorem list_zero (p x : T n) : list p x 0 = p := rfl
theorem list_succ (p x : T n) (i : Nat) :
    list p x (i+1) = list p x i ⬝ x := rfl

theorem read_iter (σ : V 3 → T n) (j : Nat) :
    sub σ (times Body.fork kr hole j).term =
      iter (σ (some (some none))) (σ none) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [times,Body.term,sub,ih]; rfl

theorem read_list (σ : V 3 → T n) (m : Nat) :
    sub σ (next gr kr Body.fork m).term =
      list (σ (some none)) (σ (some (some none))) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [next,Body.term,sub,ih]; rfl

theorem act (m j : Nat) (a b x : T n) :
    Conv (u (rule m j) ⬝ a ⬝ b ⬝ x) (list b a m ⬝ iter a x j ⬝ a) := by
  have h := (Conv.ap (RankPack.two (rule m j).term a b) (.refl x)).trans
    (Conv.beta (rule m j).term x (cons b (cons a Empty.elim)))
  unfold rule at h
  rw [Body.term,Body.term,sub,sub,read_list,read_iter] at h
  exact h

theorem pad_succ (x : T n) (i : Nat) : pad (i+1) x = k ⬝ pad i x := rfl

theorem drop (m : Nat) (b a : T n) :
    Conv (list (pad m b) a m) b := by
  suffices ∀ i : Nat, Conv (list (pad (i+m) b) a m) (pad i b) by
    have h := this 0
    rw [Nat.zero_add] at h
    exact h
  induction m with
  | zero => exact fun _ => .refl _
  | succ m ih =>
    intro i
    rw [list_succ,show i + (m+1) = i+1+m by omega]
    exact (Conv.ap (ih (i+1)) (.refl _)).trans (k_two _ _)

def call (m j : Nat) (a b : T n) := u (rule m j) ⬝ a ⬝ pad m b

theorem run (m j : Nat) (a b x : T n) :
    Conv (call m j a b ⬝ x) (b ⬝ iter a x j ⬝ a) :=
  (act _ _ _ _ _).trans (.ap (.ap (drop m b a) (.refl _)) (.refl _))

theorem extract (m j : Nat) (x a b : T n) :
    Conv (u (rule m j) ⬝ x ⬝ pad (m+1) a ⬝ b) (a ⬝ x) := by
  have e : pad m (k ⬝ a) = pad (m+1) a := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pad_succ,pad_succ a (m+1),ih]
  have h := run m j x (k ⬝ a) b
  unfold call at h
  rw [e] at h
  exact h.trans (.ap (k_two _ _) (.refl _))

theorem pad_context (c : Row) (m : Nat) :
    Context c (fun x : T (n+1) => pad m x) := by
  induction m with
  | zero => exact .hole
  | succ m ih => exact .left (old_k c) ih

theorem old_pad (m : Nat) {x : T (n+1)} (h : Old c x) : Old c (pad m x) :=
  plug (pad_context c m) h

theorem call_context (m j : Nat) {a : T (n+1)} (h : Old (rule m j) a) :
    Context (rule m j) (call m j a) :=
  .left (old_ap (old_u _) h) (pad_context _ _)

theorem old_call {a b : T (n+1)} (h : Old (rule m j) a) (g : Old (rule m j) b) :
    Old (rule m j) (call m j a b) := plug (call_context _ _ h) g

theorem ready {a b : T (n+1)} (h : Old (rule m j) a) (g : Old (rule m j) b) :
    Exposes (rule m j) (call m j a b) := expose_u h (old_pad _ g)

theorem copy (m j : Nat) : Copies (rule m (j+1)) := by
  intro n b h
  refine ⟨_,old_pad m h,fun z => ?_⟩
  exact (run m (j+1) (k ⬝ z) b k).trans
    (.ap (.ap (.refl _) (k_two _ _)) (.refl _))

end FrontierResearch.SingleSeries

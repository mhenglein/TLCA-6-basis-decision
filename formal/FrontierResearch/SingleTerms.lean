import FrontierResearch.SingleGrade

/-! Keep the leading and inner operands visible. The remaining tail
is counted implicitly. All equalities of actions are beta conversions. -/
namespace FrontierResearch.SingleTerms
open T SingleWire SingleLength SingleGrade
open SingleShape (Block dot letter nest feed_append)
open SingleTail (Form row pair shift finish)
open SingleRetract (eval degrees)
open SingleSeries (pad old_pad)
open LastBlock (feed)

def args (x p : T 1) : List Block → T 1
  | [] => p
  | s :: ss => args x (p ⬝ eval x s) ss

theorem expand (σ : V 3 → T 1) (v : TriadRows.Row) (ss : List Block) :
    sub σ (feed v ss).term = args (σ none) (sub σ v.term) ss := by
  induction ss generalizing v with
  | nil => rfl
  | cons s ss ih => rw [feed,ih,Body.term,sub,SingleTail.read,args]

theorem count (x p : T 1) (ss : List Block) : Added p ss.length (args x p ss) := by
  induction ss generalizing p with
  | nil => exact .same (.refl _)
  | cons s ss ih =>
    rw [List.length_cons,Nat.add_comm]
    exact merge (extra (.same (.refl p)) _) (ih _)

theorem join (x p : T 1) (ss ts : List Block) :
    args x p (ss ++ ts) = args x (args x p ss) ts := by
  induction ss generalizing p with
  | nil => rfl
  | cons s ss ih => exact ih _

theorem drop (x p : T 1) (ss : List Block) :
    Conv (args x (pad ss.length p) ss) p := finish (count _ _ _)

def inner (f : Form) (a x : T 1) := args x a f.qs ⬝ x

theorem act (f : Form) (a b x : T 1) :
    Added (args x b f.ps ⬝ inner f a x ⬝ eval x f.first)
      f.rest.length (pair f a b ⬝ x) := by
  have aux (y z : T 1) (σ : V 3 → T 1) (eq : σ = cons x (cons z (cons y Empty.elim)))
      (ho : sub σ (letter f.swap).term = b)
      (hi : sub σ (letter (!f.swap)).term = a) :
      Added (args x b f.ps ⬝ inner f a x ⬝ eval x f.first)
        f.rest.length (u (row f) ⬝ y ⬝ z ⬝ x) := by
    have ex : σ none = x := by rw [eq]; rfl
    have e := (Conv.ap (RankPack.two (row f).term y z) (.refl x)).trans
      (Conv.beta (row f).term x (cons z (cons y Empty.elim)))
    rw [← eq] at e
    apply before _ e
    unfold row SingleShape.nest
    rw [feed_append,feed,feed,feed]
    apply shift _ (SingleTail.feed_count σ f.rest _)
    rw [Body.term,sub,Body.term,sub,Body.term,sub,SingleTail.read,SingleTail.read,
      expand,expand,hi,ho,ex]
    exact .refl _
  unfold pair
  split
  next e => exact aux _ _ _ rfl (by rw [e]; rfl) (by rw [e]; rfl)
  next e =>
    have v : f.swap = false := Bool.eq_false_iff.mpr e
    exact aux _ _ _ rfl (by rw [v]; rfl) (by rw [v]; rfl)

theorem all (f : Form) (a b x : T 1) :
    Added (args x b f.ps ⬝ inner f a x) (R f) (pair f a b ⬝ x) := by
  unfold R
  rw [Nat.add_comm]
  exact merge (extra (.same (.refl _)) _) (act f a b x)

theorem lead (f : Form) (a b x : T 1) :
    Added (b ⬝ inner f a x) (R f) (pair f a (pad f.ps.length b) ⬝ x) :=
  shift (push (drop x b f.ps) _) (all _ _ _ _)

theorem take (f : Form) (a x : T 1) :
    Conv (inner f (pad f.qs.length a) x) (a ⬝ x) := push (drop x a f.qs) _

theorem skip (f : Form) (a x : T 1) :
    Conv (inner f (pad (f.qs.length+1) a) x) a := by
  rw [pad_add]
  exact (take f _ x).trans (k_two _ _)

end FrontierResearch.SingleTerms

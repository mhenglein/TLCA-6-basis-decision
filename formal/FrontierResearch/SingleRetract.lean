import FrontierResearch.SingleShape

/-! The last outer argument need not be a leaf. Project it as an operation,
then use it twice on a common right inverse. -/
namespace FrontierResearch.SingleRetract
open T Consume SingleShape
open TriadRows (Row hole)
open LastBlock (basis last feed shape delay delay_tree)

def row (i : Bool) (ps qs : List Block) (r : Block) :=
  nest i (ps ++ [r]) (qs ++ [dot]) []

def degrees : Block → Nat
  | .leaf _ => 0
  | .fork p _ => degrees p + 1

def eval (z : T n) : Block → T n
  | .leaf _ => z
  | .fork s t => eval z s ⬝ eval z t

theorem retract (r : Block) (z : T n) (j : Nat) :
    Conv (eval (delay z (degrees r + j)) r) (delay z j) := by
  induction r generalizing j with
  | leaf => rw [degrees,Nat.zero_add,eval]; exact .refl _
  | fork p q f _ =>
    rw [degrees,Nat.succ_add,eval]
    exact (Conv.ap (f (j+1)) (.refl _)).trans (k_two _ _)

theorem unpad (r : Block) (z : T n) :
    Conv (eval (delay z (degrees r)) r) z := retract r z 0

def body (a b : T n) (r : Block) :=
  wk a ⬝ eval (var (n := n+1) none) r ⬝ (wk b ⬝ var none)

theorem row_eq (i : Bool) (ps qs : List Block) (r : Block) :
    row i ps qs r =
      .fork (.fork (feed (letter i) ps) (last r)) (.fork (feed (letter (!i)) qs) hole) := by
  unfold row nest
  rw [feed_append,feed_append]
  rfl

theorem block_eval (r : Block) (σ : V 2 → T n) :
    sub (liftSub σ) (last r).term = eval (var (n := n+1) none) r := by
  induction r with
  | leaf => rfl
  | fork p q f g => rw [last,Body.term,sub,eval,f,g]

variable {i : Bool} {ps qs : List Block} {r : Block}

theorem make (ha : Tree (basis (row i ps qs r)) (a : T n))
    (hb : Tree (basis (row i ps qs r)) b) :
    ∃ w, Tree (basis (row i ps qs r)) w ∧ Conv w (lam (body a b r)) := by
  let c := row i ps qs r
  have hk : K ∈ basis c := .tail _ (.head _)
  let u := sub (n := n) Empty.elim (Rule.term ⟨3,c⟩)
  have hu : Tree (basis c) u := .atom (.head _)
  let A := delay a ps.length
  let B := delay b qs.length
  have ta := delay_tree hk ha ps.length
  have tb := delay_tree hk hb qs.length
  have result (σ : V 2 → T n)
      (h : sub (liftSub σ) (letter i).term = wk A)
      (g : sub (liftSub σ) (letter (!i)).term = wk B) :
      Conv (sub (liftSub σ) c.term) (body a b r) := by
    have s := LastBlock.drop ps (liftSub σ) a (a := letter i) (h ▸ Conv.refl _)
    have t := LastBlock.drop qs (liftSub σ) b (a := letter (!i)) (g ▸ Conv.refl _)
    unfold c
    rw [row_eq,Body.term,sub,Body.term,sub,Body.term,sub,block_eval]
    exact .ap (.ap s (.refl _)) (.ap t (.refl _))
  cases i with
  | false =>
    exact ⟨_,.ap (.ap hu ta) tb,(RankPack.two c.term A B).trans
      (.lam (result (cons B (cons A Empty.elim)) rfl rfl))⟩
  | true =>
    exact ⟨_,.ap (.ap hu tb) ta,(RankPack.two c.term B A).trans
      (.lam (result (cons A (cons B Empty.elim)) rfl rfl))⟩

theorem compose (ha : Tree (basis (row i ps qs r)) (a : T n))
    (hb : Tree (basis (row i ps qs r)) b) :
    ∃ w, Tree (basis (row i ps qs r)) w ∧
      Conv w (lam (wk a ⬝ (wk b ⬝ var none))) := by
  have tk : Tree (basis (row i ps qs r)) (k : T n) := .atom (.tail _ (.head _))
  obtain ⟨w,h,e⟩ := make (.ap tk ha) hb
  exact ⟨w,h,e.trans (.lam (.ap (k_two _ _) (.refl _)))⟩

theorem project (n : Nat) :
    ∃ d : T n, Tree (basis (row i ps qs r)) d ∧
      Conv d (lam (eval (var (n := n+1) none) r)) := by
  have tk : Tree (basis (row i ps qs r)) (k : T n) := .atom (.tail _ (.head _))
  obtain ⟨d,h,e⟩ := make tk tk
  exact ⟨d,h,e.trans (.lam (k_two _ _))⟩

theorem apply_at {v : T n} {s : T (n+1)} (e : Conv v (lam s)) (z : T (n+1)) :
    Conv (wk v ⬝ z) (sub (cons z (fun i => var (some i))) s) := by
  have a := Cancel.conv_substitute e (fun i : V n => var (n := n+1) (some i))
  erw [sub_renaming (n := n+1) v some] at a
  exact (Conv.ap a (.refl _)).trans (Conv.beta s z (fun i => var (some i)))

theorem old_at (t : T n) (z : T (n+1)) :
    sub (cons z (fun i => var (some i))) (wk t) = wk t := by
  unfold wk
  erw [Parallel.sub_ren,sub_renaming]

theorem eval_at (r : Block) (z : T (n+1)) :
    sub (cons z (fun i => var (some i))) (eval (var none) r) = eval z r := by
  induction r with
  | leaf => rfl
  | fork p q f g => rw [eval,sub,eval,f,g]

theorem tower (n j : Nat) :
    ∃ w : T n, Tree (basis (row i ps qs r)) w ∧
      Conv (wk w ⬝ var none) (delay (var none) (j+1)) := by
  have tk : Tree (basis (row i ps qs r)) (k : T n) := .atom (.tail _ (.head _))
  induction j with
  | zero => exact ⟨_,tk,.refl _⟩
  | succ j ih =>
    obtain ⟨w,t,h⟩ := ih
    obtain ⟨v,u,e⟩ := compose tk t
    have a := apply_at e (var none)
    rw [sub,old_at,sub,old_at] at a
    exact ⟨v,u,a.trans (.ap (.refl _) h)⟩

/-- Build S under the last lambda using the same projected tree on both
branches. The zero-degree case needs no identity from the new basis. -/
theorem complete (i : Bool) (ps qs : List Block) (r : Block) :
    Complete (basis (row i ps qs r)) := by
  cases r with
  | leaf =>
    rw [row_eq]
    cases i <;> exact LastBlock.shape_complete _ ps qs
  | fork p q =>
    let r := Body.fork p q
    apply RankOpen.enough (.tail _ (.head _))
    intro n a b ta tb
    obtain ⟨d,td,ed⟩ := project (i := i) (ps := ps) (qs := qs) (r := r) n
    obtain ⟨g,tg,eg⟩ := compose tb td
    obtain ⟨v,tv,ev⟩ := make ta tg
    obtain ⟨w,tw,ew⟩ := tower (i := i) (ps := ps) (qs := qs) (r := r) n (degrees p)
    obtain ⟨m,tm,em⟩ := compose tv tw
    let x := var (n := n+1) none
    let y := delay x (degrees r)
    have hd := apply_at ed y
    rw [eval_at] at hd
    have hg := apply_at eg y
    rw [sub,old_at,sub,old_at] at hg
    have hv := apply_at ev y
    unfold body at hv
    rw [sub,sub,old_at,eval_at,sub,old_at] at hv
    have recover : Conv (eval y r) x := unpad r x
    have right : Conv (wk g ⬝ y) (wk b ⬝ x) := hg.trans (.ap (.refl _) (hd.trans recover))
    exact ⟨m,tm,em.trans (.lam ((Conv.ap (.refl _) ew).trans
      (hv.trans (.ap (.ap (.refl _) recover) right))))⟩

end FrontierResearch.SingleRetract

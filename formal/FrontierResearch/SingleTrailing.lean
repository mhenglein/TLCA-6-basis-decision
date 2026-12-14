import FrontierResearch.SingleLive

/-! When U takes its outer head first and has no padding before the
inner child, exchange is impossible. Either list may be empty, and
all arguments on both spines are arbitrary trees on the final parameter. -/
namespace FrontierResearch.SingleTrailing
open T SingleTrace SingleShape SingleLive
open TriadRows (Row kr gr)
open LastBlock (basis feed last delay)

def rule (qs rs : List Block) := nest false [] qs rs

theorem live_block (p : Block) (h : Live c z) : Live c (run a b z (last p)) := by
  induction p with
  | leaf => exact h
  | fork _ _ f g => exact .ap f g

theorem live_feed (ps : List Block) (h : Live c (run a b z d)) (hz : Live c z) :
    Live c (run a b z (feed d ps)) := by
  induction ps generalizing d with
  | nil => exact h
  | cons p ps ih =>
    exact ih (d := .fork d (last p)) (.ap h (live_block p hz))

theorem duration (h : E c p j) (t : E c p l) : j = l := by
  have nz {v : Raw} {i : Nat} (e : E c v 0) (d : E c v (i+1)) : False := by
    have a := (k_one (delay (interp c F) i)).symm.trans (Conv.trans (Conv.symm d) e)
    have path := Head.expose_name (show Conv _ (interp c F) from a)
    cases path with
    | more m _ => cases m
  induction j generalizing l p with
  | zero =>
    cases l with
    | zero => rfl
    | succ => exact (nz h t).elim
  | succ j ih =>
    cases l with
    | zero => exact (nz t h).elim
    | succ => exact congrArg Nat.succ (ih (spill h X) (spill t X))

/-- If the supplied head is plain and the result fails to be live, the
head must erase at least the entire list. -/
theorem recover (h : Plain c (run a b z d)) (hz : Live c z)
    (no : ¬ Live c (run a b z (feed d ps))) :
    ¬¬ ∃ j, E c (run a b z d) (j + ps.length) := by
  intro short
  induction ps generalizing d with
  | nil =>
    exact no (.quiet h (fun j e => short ⟨j,e⟩))
  | cons p ps ih =>
    apply no (live_feed (p :: ps) (.quiet h ?_) hz)
    intro j e
    cases j with
    | zero => exact no (live_feed ps (d := .fork d (last p)) (.over e) hz)
    | succ j =>
      have e' := spill e (run a b z (last p))
      apply ih (d := .fork d (last p)) (.eraser e') no
      rintro ⟨k,w⟩
      have eq : j = k + ps.length := duration e' w
      subst j
      exact short ⟨k,e⟩

theorem ignore_raw (ps : List Block) (h : E c (run a b z d) (j + ps.length)) :
    E c (run a b z (feed d ps)) j := by
  induction ps generalizing d with
  | nil => exact h
  | cons p ps ih => exact ih (d := .fork d (last p)) (spill h _)

theorem wk_delay (t : T n) (j : Nat) : wk (delay t j) = delay (wk t) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (T.ap k) ih

theorem wk_conv {s : T n} (h : Conv s t) : Conv (wk s) (wk t) := by
  have a := Cancel.conv_substitute h (fun i => var (n := n+1) (some i))
  erw [sub_renaming (n := n+1) s some,sub_renaming (n := n+1) t some] at a
  exact a

theorem lift_e {s : T n} (h : Conv s (delay t j)) : Conv (wk s) (delay (wk t) j) := by
  rw [← wk_delay]
  exact wk_conv h

theorem abstract_e {t : T n} {s : T (n+1)} (h : Conv s (delay (wk t) j)) :
    Conv (lam s) (delay t (j+1)) := by
  rw [← wk_delay] at h
  exact (Conv.lam h).trans (k_one _).symm

theorem ignore_feed (ps : List Block) (σ : V 3 → T n)
    (h : Conv (sub σ d.term) (delay t (j + ps.length))) :
    Conv (sub σ (feed d ps).term) (delay t j) := by
  induction ps generalizing d with
  | nil => exact h
  | cons p ps ih =>
    apply ih (d := .fork d (last p))
    exact (Conv.ap h (.refl _)).trans (k_two _ _)

variable {qs rs : List Block}

/-- The outer head ignores the child and the whole suffix. This makes
U a itself an eraser, even before supplying the two missing operands. -/
theorem ignores_both (e : E (rule qs rs) a (j + rs.length + 1)) :
    E (rule qs rs) (.u ⋄ a) (j+2) := by
  let c := rule qs rs
  let A := interp c a
  let σ := liftSub (liftSub (cons (m := 0) A Empty.elim))
  have h : Conv (wk (wk A)) (delay (wk (wk (interp c F))) (j + rs.length + 1)) :=
    lift_e (lift_e e)
  apply Conv.trans (Conv.beta (lam (lam c.term)) A Empty.elim)
  apply abstract_e
  apply abstract_e
  apply ignore_feed rs σ (d := .fork kr (feed gr qs))
  exact (Conv.ap h (.refl _)).trans (k_two _ _)

/-- The second older term ignores every inner operand. Its value can
be transported under the remaining binder before dropping the suffix. -/
theorem ignores_last
    (eb : E (rule qs rs) b (k' + qs.length))
    (ea : E (rule qs rs) (a ⋄ run a b z (feed gr qs)) (j + rs.length)) :
    E (rule qs rs) (.u ⋄ a ⋄ b) (j+1) := by
  let c := rule qs rs
  let A := interp c a
  let B := interp c b
  let f := interp c F
  let σ := liftSub (cons B (cons (m := 0) A Empty.elim))
  have child : Conv (sub σ (feed gr qs).term) (delay (wk f) k') :=
    ignore_feed qs σ (d := gr) (lift_e eb)
  have at_z : E c (run a b z (feed gr qs)) k' :=
    ignore_raw qs (d := gr) eb
  have same := child.trans (lift_e at_z).symm
  apply Conv.trans (RankPack.two c.term A B)
  apply abstract_e
  apply ignore_feed rs σ (d := .fork kr (feed gr qs))
  exact (Conv.ap (.refl (wk A)) same).trans (lift_e ea)

theorem no_long (ha : Plain c a) (hz : Live c z)
    (hb : Live c (run a b z (feed gr qs)))
    (no : ¬ Live c (run a b z (rule qs rs))) :
    ¬¬ ∃ j, E c a (j + rs.length + 1) := by
  intro short
  let d := Body.fork kr (feed gr qs)
  apply no (live_feed rs (d := d) (.ap (.quiet ha ?_) hb) hz)
  intro j e
  cases j with
  | zero => exact no (live_feed rs (d := d) (.over e) hz)
  | succ j =>
    have e' := spill e (run a b z (feed gr qs))
    apply recover (d := d) (.eraser e') hz no
    rintro ⟨l,t⟩
    have eq : j = l + rs.length := duration e' t
    subst j
    exact short ⟨l,e⟩

theorem live (qs rs : List Block) : RuleOK (rule qs rs) := by
  intro a b z ab hz no
  rcases open_live ab .u1 with ⟨pa,pb,s⟩ | ⟨la,lb⟩
  · have va : Plain (rule qs rs) a := by
      cases pa with
      | ap _ h => exact h
      | eraser e =>
        obtain ⟨_,he⟩ := extend .u1 e b
        exact (s _ he).elim
    have ch : ¬ Live (rule qs rs) (run a b z (feed gr qs)) := by
      intro h
      apply no_long va hz h no
      rintro ⟨j,e⟩
      exact s _ (spill (ignores_both e) b)
    apply recover (d := gr) (a := a) (b := b) pb hz ch
    rintro ⟨k',eb⟩
    have ec := ignore_raw qs (a := a) (b := b) (z := z) (d := gr) eb
    apply recover (d := .fork kr (feed gr qs)) (.ap va (.eraser ec)) hz no
    rintro ⟨j,ea⟩
    exact s _ (ignores_last eb ea)
  · have ch := live_feed qs (a := a) (b := b) (d := gr) lb hz
    rcases open_live la .u with ⟨_,pa,s⟩ | ⟨_,ha⟩
    · apply no_long pa hz ch no
      rintro ⟨j,e⟩
      exact s _ (ignores_both e)
    exact no (live_feed rs (d := .fork kr (feed gr qs)) (.ap ha ch) hz)

theorem blocked (qs rs : List Block) : ¬ Complete (basis (rule qs rs)) :=
  SingleLive.fails (live qs rs)

theorem square : ¬ Complete (basis (rule [dot] [.fork dot dot])) :=
  blocked _ _

end FrontierResearch.SingleTrailing

import FrontierResearch.SingleCycleBase

/-! The two right passages cannot both have nonnegative gain. -/
namespace FrontierResearch.SingleCyclePrice
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (last basis)
open SingleShape (Block dot)
open SingleShadowBase (same equal)
variable {c d x y : Row} {a b p t z q : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {w : Block} {v : V 3} {D : Int} {cut : Row → Bool}
open SingleCycleBase

open SingleShadowBase (reserved reserve forbid)

def price (cut : Row → Bool) (v : V 3) : Row → List Row → Int → Bool
  | .leaf i, _, D => !(decide (i=v)) || decide (0≤D)
  | .fork x y, f, D =>
    (cut (.fork x y) && decide (0≤D)) ||
    (price cut v x f (D+1) &&
      price cut v y (x::f) (if f.any (same (.fork x y)) then D else D-1))

def Valid (c : Row) (N : Nat) (cut : Row → Bool) (v : V 3) : Prop :=
  ∀ {a b z d e r n m}, cut d → Walk c a b z d v e r n →
    On c (assign a b z v) r m → n<N → e.length ≤ r.length

def noneOf (_ : Row) := false

theorem empty : Valid c N noneOf v := by
  intro _ _ _ _ _ _ _ _ h
  contradiction

theorem gain {f : List Row} (h : IH c w N) (u : Valid c N cut v)
    (res : reserved c a b z f) (g : Walk c a b z d v e r n)
    (act : On c (assign a b z v) r m) (k : n<N) (ok : price cut v d f D) :
    (e.length : Int) ≤ r.length+D := by
  induction d generalizing e n f D with
  | leaf =>
    cases g
    simp [price] at ok
    omega
  | fork x y ih jh =>
    rw [price,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    rcases ok with ⟨a,b⟩|⟨i,j⟩
    · have := u a g act k
      have := of_decide_eq_true b
      omega
    cases g with
    | left f =>
      have := ih res f k i
      rw [List.length_cons] at this
      omega
    | right p q =>
      have a := h p (along q act) (by omega)
      have z := a.1
      have t := jh (reserve res p) q (by omega) j
      split at t
      · rename_i v
        have b : ¬ _ := fun l => forbid res v (a.2.2 l).1
        omega
      omega

def fine (w : Block) := price noneOf thd (last w) [] 1

def token (w : Block) := same (SingleCycleBase.target w)

theorem rightmost (h : IH c w N)
    (p : Pass c (run a b t (last w)) (t ⋄ t) e s i) (q : Pass c t t s r j)
    (act : On c t r m) (k : i+j<N) : e.length ≤ r.length := by
  have a' := h p (.right q act) (by omega)
  have b' := h q act (by omega)
  have u := a'.1
  have v := b'.1
  by_cases le : s.length ≤ e.length
  · by_cases ne : r.length ≤ s.length
    · have cmp : Later c (t ⋄ t) (SingleCycleBase.T w t) := (b'.2.1 ne).resolve_left (fun d => d ⟨_,_,act⟩)
      have d : After c (run a b t (SingleCycleBase.target w)) (t ⋄ t) := weak a' le
      rw [stable] at d
      have down : Later c (t ⋄ t) (t ⋄ t) := by
        intro E M A
        obtain ⟨_,_,l,a'⟩ := cmp A
        obtain ⟨_,_,n,u⟩ := d a'
        exact ⟨_,_,Nat.lt_of_le_of_lt n l,u⟩
      exact (no_loop down ⟨_,_,.right q act⟩).elim
    omega
  omega

theorem primary (h : IH c w N) (ok : fine w)
    (v : Walk c a b t (SingleCycleBase.target w) thd e r n) (act : On c t r m) (k : n<N) :
    e.length ≤ r.length ∧ (w=dot → headK c t → e.length < r.length) := by
  unfold SingleCycleBase.target at v
  cases v with
  | left f =>
    have z := gain h empty (SingleShadowTest.free _ _ _ _) f act k ok
    rw [List.length_cons] at z
    refine ⟨by omega,fun b _ => ?_⟩
    subst w
    cases f
    exact Nat.lt_succ_self _
  | right p q =>
    have j := h p (along q act) (by omega)
    have g := j.1
    refine ⟨?_,fun b t' => ?_⟩
    · cases q with
      | left v =>
        cases v
        exact g
      | right y v =>
        cases v
        exact rightmost h p y act k
    subst w
    exact (excludes t' p).elim

theorem valid (h : IH c w N) (u : fine w) : Valid c N (token w) thd := by
  intro _ _ _ _ _ _ _ _ e g a l
  cases equal e
  exact (primary h u g a l).1

end FrontierResearch.SingleCyclePrice

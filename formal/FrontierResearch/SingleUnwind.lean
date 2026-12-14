import FrontierResearch.SinglePeriod

/-! Positive leading multiplicity. Feed U itself to the rule. Each
layer can be removed while handing the next layer a new first argument.
The final selector accounts for every leftover operand. -/
namespace FrontierResearch.SingleUnwind
open T SingleWire SingleSeries SingleLength
open LastBlock (basis)

theorem extra (a h : T n) (m : Nat) :
    Added (h ⬝ a ⬝ a) m (list h a (m+2)) := by
  induction m with
  | zero => exact .same (.refl _)
  | succ m ih => exact .push ih (.refl _)

/-- The first argument is always a. There are m+1 operands left over
after the first two. -/
theorem stack (m j : Nat) (a h z : T n) :
    ∃ w, Added (h ⬝ a ⬝ w) (m+1) (u (rule (m+1) j) ⬝ a ⬝ h ⬝ z) := by
  cases m with
  | zero => exact ⟨_,.push (.same (.refl _)) (act 1 j a h z)⟩
  | succ m => exact ⟨a,.push (.push (extra a h m) (.refl _)) (act (m+2) j a h z)⟩

def selector (m j : Nat) (a : T n) : Nat → T n
  | 0 => a
  | i+1 => pad (m+1) (u (rule m j) ⬝ selector m j a i)

theorem stored {a : T (n+1)} (h : Old (rule m j) a) (i : Nat) :
    Old (rule m j) (selector m j a i) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact old_pad _ (old_ap (old_u _) ih)

def final (m j : Nat) (a x w : T n) := list a x m ⬝ iter x w j ⬝ x

theorem unwind (m j i : Nat) (a x z : T n) :
    let v : T n := u (rule (m+1) j)
    ∃ w, Added (final (m+1) j a x w) ((i+1)*m+1)
      (v ⬝ selector (m+1) j a i ⬝ iter v x (i+1) ⬝ z) := by
  dsimp only
  induction i generalizing z with
  | zero =>
    obtain ⟨w,r⟩ := stack m j a (u (rule (m+1) j) ⬝ x) z
    have d := merge (Added.same (act (m+1) j x a w)) r
    rw [Nat.zero_add] at d
    rw [Nat.one_mul]
    exact ⟨w,d⟩
  | succ i ih =>
    let v : T n := u (rule (m+1) j)
    let p := v ⬝ selector (m+1) j a i
    let t := iter v x (i+1)
    obtain ⟨w,r⟩ := stack m j (pad (m+2) p) (v ⬝ t) z
    have d := merge (Added.same (extract (m+1) j t p w)) r
    rw [Nat.zero_add] at d
    obtain ⟨b,e⟩ := strip d
    obtain ⟨y,g⟩ := ih b
    rw [Nat.succ_mul (i+1),show (i+1)*m+m+1 = (i+1)*m+1+m by omega]
    exact ⟨y,merge g e⟩

def Correct (m j : Nat) (a : T n) :=
  ∀ x w, Conv (final (m+1) j a x w) (pad (j*m+1) x)

theorem one (j : Nat) : Correct 0 j (pad 2 k : T n) := by
  intro x w
  rw [Nat.mul_zero]
  exact .ap ((Conv.ap (k_two (k ⬝ k) x) (.refl _)).trans (k_two _ _)) (.refl _)

theorem many (m j : Nat) {d : T n} (v : Wraps d (j*(m+1)+4)) :
    Correct (m+1) j (pad m d) := by
  intro x w
  have h := (Conv.ap (drop m d x) (.refl x)).trans (v x)
  have r := (Conv.ap h (.refl x)).trans (k_two (pad (j*(m+1)+3) x) x)
  have t := (Conv.ap r (.refl (iter x w j))).trans (k_two (pad (j*(m+1)+2) x) _)
  exact (Conv.ap t (.refl x)).trans (k_two _ _)

theorem identity (m j : Nat) {a : T (n+1)}
    (h : Old (rule (m+1) (j+1)) a) (v : Correct m (j+1) a) :
    ∃ i : T (n+1), Old (rule (m+1) (j+1)) i ∧ ∀ x, Conv (i ⬝ x) x := by
  let c := rule (m+1) (j+1)
  have r : Old c (u c : T (n+1)) := old_u _
  refine ⟨_,old_call r (old_ap r (stored h j)),fun x => ?_⟩
  obtain ⟨w,t⟩ := unwind m (j+1) j a x (u c)
  have b := merge (Added.same (v x w)) t
  rw [Nat.zero_add] at b
  exact (run _ _ _ _ _).trans (zero (cancel _ 0 b))

theorem complete (m j : Nat) : Complete (basis (rule (m+1) (j+2))) := by
  apply SinglePeriod.from_identity
  intro n
  cases m with
  | zero => exact identity 0 (j+1) (old_pad 2 (old_k _)) (one _)
  | succ m =>
    obtain ⟨d,h,v⟩ := SinglePeriod.depth n m j
    exact identity (m+1) (j+1) (old_pad m h) (many _ _ v)

end FrontierResearch.SingleUnwind

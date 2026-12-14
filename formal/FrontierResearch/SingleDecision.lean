import FrontierResearch.SingleShape
import FrontierResearch.SinglePath

/-! The no-self-application criterion and the full two-copy corollary.
The latter needs no typing or subtree promise. -/
namespace FrontierResearch.SingleDecision
open TriadRows (Row hole gr kr)
open LastBlock (basis last feed shape shape_complete)
open SingleShape
open SinglePath (bound weight)

def copies : Row → Nat
  | .leaf none => 1
  | .leaf (some _) => 0
  | .fork s t => copies s + copies t

def noXX : Row → Prop
  | .leaf _ => True
  | .fork s t => noXX s ∧ noXX t ∧ (s = hole → t ≠ hole)

def dots (n : Nat) := List.replicate n dot

theorem one_block (h : noXX (last p)) : p = dot := by
  induction p with
  | leaf i => match i with
    | none => rfl
  | fork p q f g =>
    have a := f h.1
    have b := g h.2.1
    exact (h.2.2 (a ▸ rfl) (b ▸ rfl)).elim

theorem simple_feed (ps : List Block) (h : noXX (feed a ps)) :
    noXX a ∧ ps = dots ps.length := by
  induction ps generalizing a with
  | nil => exact ⟨h,rfl⟩
  | cons p ps ih =>
    obtain ⟨v,w⟩ := ih (a := .fork a (last p)) h
    refine ⟨v.1,?_⟩
    simp only [dots,List.length_cons,List.replicate_succ,one_block v.2.1]
    exact congrArg (List.cons dot) w

theorem stronger (h : bound j c) (le : j ≤ i) : bound i c := by
  induction c generalizing i j with
  | leaf v =>
    match v with
    | none | some none | some (some none) =>
      simp only [bound,decide_eq_true_eq] at h ⊢
      exact Int.le_trans h le
  | fork _ _ f g =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr
      ⟨f a (Int.add_le_add_right le 1),g b (Int.sub_le_sub_right le 1)⟩

theorem push (h : bound (j+1) c) (le : 0 ≤ j) : bound j (.fork c hole) := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨h,?_⟩
  change decide ((-1 : Int) ≤ j - 1) = true
  exact decide_eq_true (by omega)

theorem padding (m : Nat) (h : bound j c) (le : 0 ≤ j) :
    bound j (feed c (dots m)) := by
  induction m generalizing c with
  | zero => exact h
  | succ m ih =>
    exact ih (c := .fork c hole) (push (stronger h (by omega : j ≤ j+1)) le)

theorem letter_bound (i : Bool) : bound 1 (letter i) := by cases i <;> rfl

theorem shift (a : Row) (m : Nat) :
    feed a (dots (m+1)) = .fork (feed a (dots m)) hole := by
  unfold dots
  rw [List.replicate_succ',feed_append]
  rfl

theorem trailing (i : Bool) (m n r : Nat) :
    ¬ Complete (basis (nest i (dots m) (dots (n+1)) (dots (r+1)))) := by
  apply weight
  unfold nest
  rw [shift,shift]
  apply push _ (by decide)
  apply padding _ _ (by decide)
  apply Bool.and_eq_true_iff.mpr
  exact ⟨stronger (padding m (letter_bound i) (by decide)) (by decide),
    push (padding n (letter_bound (!i)) (by decide)) (by decide)⟩

theorem nonzero (h : ps ≠ ([] : List Block)) : ∃ m, ps.length = m+1 := by
  cases ps with
  | nil => exact (h rfl).elim
  | cons => exact ⟨_,rfl⟩

theorem ordinary (i : Bool) (m n : Nat) :
    nest i (dots (m+1)) (dots (n+1)) [] = shape i (dots m) (dots n) := by
  unfold nest
  rw [shift,shift]
  cases i <;> rfl

/-- No x x, any number of x leaves (including zero). -/
theorem classification (o : once c) (simple : noXX c) :
    Complete (basis c) ↔ ∃ i m n, c = shape i (dots m) (dots n) := by
  constructor
  · intro complete
    obtain ⟨i,ps,qs,rs,rfl,inner,outer⟩ := position o complete
    obtain ⟨root,r⟩ := simple_feed rs (a := .fork _ _) simple
    have p := (simple_feed ps root.1).2
    have q := (simple_feed qs root.2.1).2
    obtain ⟨n,s⟩ := nonzero (ps := qs) (by intro e; subst qs; cases inner)
    rw [s] at q
    cases rs with
    | nil =>
      obtain ⟨m,t⟩ := nonzero (outer.resolve_right (fun h => h rfl))
      rw [t] at p
      exact ⟨i,m,n,by rw [p,q,ordinary]⟩
    | cons a rs =>
      rw [p,q,r] at complete
      exact (trailing i ps.length n rs.length complete).elim
  · rintro ⟨i,m,n,rfl⟩
    exact shape_complete _ _ _

/-- Recognize the two nonempty lists on raw syntax. -/
def chain (i : Bool) : Row → Bool
  | .leaf (some none) => i
  | .leaf (some (some none)) => !i
  | .fork p (.leaf none) => chain i p
  | _ => false

def accepts : Row → Bool
  | .fork (.fork p (.leaf none)) (.fork q (.leaf none)) =>
    (chain false p && chain true q) || (chain true p && chain false q)
  | _ => false

theorem chain_iff (i : Bool) (p : Row) :
    chain i p ↔ ∃ m, p = feed (letter i) (dots m) := by
  constructor
  · intro h
    induction p with
    | leaf v =>
      match v with
      | none => contradiction
      | some none | some (some none) =>
        cases i <;> first | exact ⟨0,rfl⟩ | contradiction
    | fork p q f _ =>
      match q with
      | .leaf none =>
        obtain ⟨m,rfl⟩ := f h
        exact ⟨m+1,(shift _ _).symm⟩
      | .leaf (some _) | .fork _ _ => contradiction
  · rintro ⟨m,rfl⟩
    induction m with
    | zero => cases i <;> rfl
    | succ m ih => rw [shift]; exact ih

theorem read (h : accepts c) : ∃ i m n, c = shape i (dots m) (dots n) := by
  unfold accepts at h
  split at h
  · rcases Bool.or_eq_true_iff.mp h with a | a
    all_goals
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨m,rfl⟩ := (chain_iff _ _).mp p
      obtain ⟨n,rfl⟩ := (chain_iff _ _).mp q
      first | exact ⟨false,m,n,rfl⟩ | exact ⟨true,m,n,rfl⟩
  · contradiction

theorem write (i : Bool) (m n : Nat) : accepts (shape i (dots m) (dots n)) := by
  have p := (chain_iff i _).mpr ⟨m,rfl⟩
  have q := (chain_iff (!i) _).mpr ⟨n,rfl⟩
  cases i
  · exact Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨p,q⟩))
  · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨p,q⟩))

theorem decision (o : once c) (simple : noXX c) :
    Complete (basis c) ↔ accepts c := by
  rw [classification o simple]
  exact ⟨fun ⟨_,_,_,e⟩ => e ▸ write _ _ _,read⟩

theorem positive_count (p : Block) : 1 ≤ copies (last p) := by
  induction p with
  | leaf => exact Nat.le_refl _
  | fork _ _ f _ => exact Nat.le_trans f (Nat.le_add_right _ _)

theorem count_feed (a : Row) (ps : List Block) :
    copies a + ps.length ≤ copies (feed a ps) := by
  induction ps generalizing a with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have h := ih (.fork a (last p))
    have k := positive_count p
    rw [copies] at h
    rw [feed,List.length_cons]
    omega

theorem small_block (h : copies (last p) ≤ 1) : p = dot := by
  cases p with
  | leaf i => match i with
    | none => rfl
  | fork p q =>
    rw [last,copies] at h
    exact (Nat.not_succ_le_self 1 (Nat.le_trans
      (Nat.add_le_add (positive_count p) (positive_count q)) h)).elim

theorem short_feed (h : copies (feed a ps) ≤ copies a + 1) (n : ps ≠ []) : ps = [dot] := by
  cases ps with
  | nil => exact (n rfl).elim
  | cons p ps =>
    have b := count_feed (.fork a (last p)) ps
    have k := positive_count p
    rw [copies] at b
    rw [feed] at h
    have u : ps.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp u,small_block (p := p) (by omega)]

/-- The two-copy theorem quantifies over all binary bodies, including
those containing x x. No enumeration of representing programs. -/
theorem sixty (o : once c) (count : copies c = 2) :
    Complete (basis c) ↔ c = S.body ∨ c = shape true [] [] := by
  constructor
  · intro complete
    obtain ⟨i,ps,qs,rs,rfl,inner,outer⟩ := position o complete
    have nonempty : qs ≠ [] := by intro e; subst qs; cases inner
    have a := count_feed (letter i) ps
    have b := count_feed (letter (!i)) qs
    let top := Body.fork (feed (letter i) ps) (feed (letter (!i)) qs)
    have d := count_feed top rs
    change copies (feed top rs) = 2 at count
    rw [count] at d
    unfold top at d
    rw [copies] at d
    have pos := List.length_pos_iff.mpr nonempty
    have out : 0 < ps.length ∨ 0 < rs.length := outer.imp List.length_pos_iff.mpr List.length_pos_iff.mpr
    have q := short_feed (a := letter (!i)) (by omega) nonempty
    cases rs with
    | nil =>
      have p := short_feed (a := letter i) (by simp only [List.length_nil] at d out; omega)
        (outer.resolve_right (fun e => e rfl))
      rw [p,q]
      cases i
      · exact .inl rfl
      · exact .inr rfl
    | cons r rs =>
      rw [List.length_cons] at d
      have p : ps = [] := List.length_eq_zero_iff.mp (by omega)
      have s := short_feed (a := top) (ps := r :: rs)
        (by rw [count]; unfold top; rw [copies]; omega) (by intro e; cases e)
      rw [p,q,s] at complete
      exact (trailing i 0 0 0 complete).elim
  · rintro (rfl | rfl)
    · exact shape_complete false [] []
    · exact shape_complete true [] []

end FrontierResearch.SingleDecision

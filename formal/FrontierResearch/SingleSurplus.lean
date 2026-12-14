import FrontierResearch.SingleDepth

/-! Remove the J unary U layers with chosen selectors. At least two
trailing copies permit independent selection of the last two positions. -/
namespace FrontierResearch.SingleSurplus
open T SingleWire SingleLength SingleMany SingleDepth
open SingleSeries (pad list iter old_pad drop)
open LastBlock (basis)

def prepare (m : Nat) (p : T n) := match m with
  | 0 => k ⬝ p
  | _+1 => p

theorem keep {p : T (n+1)} (h : Old c p) (m : Nat) : Old c (prepare m p) := by
  cases m with
  | zero => exact old_ap (old_k _) h
  | succ _ => exact h

theorem initial (m j : Nat) (p h z : T n) :
    let a := prepare m p
    Added (h ⬝ p) m (list h a m ⬝ iter a z (j+1)) := by
  cases m with
  | zero => exact .same (.ap (.refl _) (k_two _ _))
  | succ m =>
    change Added _ _ (list h p (m+1) ⬝ iter p z (j+1))
    rw [first]
    exact .push (operands _ _ _) (.refl _)

theorem entry (m j r : Nat) (p h z : T n) :
    ∃ w, Added (h ⬝ p ⬝ w) (m+r)
      (u (rule m (j+1) r) ⬝ prepare m p ⬝ h ⬝ z) := by
  have a := before (more (initial m j p h z) (prepare m p) (r+1))
    (act m (j+1) r (prepare m p) h z)
  exact strip a

def arg (m j r : Nat) (a : T n) : Nat → T n
  | 0 => prepare m a
  | i+1 => prepare m (pad (m+r+1) (u (rule m j r) ⬝ arg m j r a i))

theorem stored {a : T (n+1)} (h : Old (rule m j r) a) (i : Nat) :
    Old (rule m j r) (arg m j r a i) := by
  induction i with
  | zero => exact keep h _
  | succ _ ih => exact keep (old_pad _ (old_ap (old_u _) ih)) _

def last (m j r : Nat) (p x w : T n) := list (list p x m ⬝ iter x w j) x (r+1)

theorem descend (m j r i : Nat) (p x z : T n) :
    let v := u (rule m (j+1) (r+1))
    ∃ w, Added (last m (j+1) (r+1) p x w) ((i+1)*(m+r)+1)
      (v ⬝ arg m (j+1) (r+1) p i ⬝ iter v x (i+1) ⬝ z) := by
  let v : T n := u (rule m (j+1) (r+1))
  dsimp only
  induction i generalizing z with
  | zero =>
    obtain ⟨w,h⟩ := entry m j (r+1) p (v ⬝ x) z
    have d := merge (Added.same (act m (j+1) (r+1) x p w)) h
    rw [Nat.zero_add] at d
    rw [Nat.one_mul]
    exact ⟨w,d⟩
  | succ i ih =>
    let t := iter v x (i+1)
    let q := v ⬝ arg m (j+1) (r+1) p i
    obtain ⟨w,h⟩ := entry m j (r+1) (pad (m+(r+1)+1) q) (v ⬝ t) z
    have d := merge (Added.same (select m (j+1) (r+1) t q w)) h
    rw [Nat.zero_add] at d
    obtain ⟨b,e⟩ := strip d
    obtain ⟨y,g⟩ := ih b
    rw [Nat.succ_mul (i+1),show (i+1)*(m+r)+(m+r)+1 = (i+1)*(m+r)+1+(m+r) by omega]
    exact ⟨y,merge g e⟩

def count (m j r : Nat) := j*(m+r)+(r+2)

/-- Here J = j+1 and R = r+2. The surplus is J(m+R−2)+R. -/
theorem surplus {p : T (n+1)} (h : Old (rule m (j+1) (r+1)) p) :
    ∃ a, Old (rule m (j+1) (r+1)) a ∧ ∀ x, ∃ w,
      Added (last m (j+1) (r+1) p x w) (count m (j+1) r) (a ⬝ x) := by
  let c := rule m (j+1) (r+1)
  have v : Old c (u c : T (n+1)) := old_u _
  refine ⟨_,old_call v (old_ap v (stored h j)),fun x => ?_⟩
  obtain ⟨w,s⟩ := descend m j r j p x (u c)
  have a := run m (j+1) (r+1) (u c) (u c ⬝ arg m (j+1) (r+1) p j) x
  rw [first] at a
  unfold count
  rw [show (j+1)*(m+r)+(r+2) = (j+1)*(m+r)+1+(r+1) by omega]
  exact ⟨w,before (more s _ _) a⟩

theorem ending (m j r : Nat) (b x w : T n) :
    Conv (last m j r (pad (m+r+1) b) x w) (b ⬝ x) :=
  (act m j r x (pad (m+r+1) b) w).symm.trans (select _ _ _ _ _ _)

theorem reduce (h : Has (rule m (j+1) (r+1)) n (i+count m (j+1) r)) :
    Has (rule m (j+1) (r+1)) n i := by
  obtain ⟨b,g,t⟩ := h
  obtain ⟨a,f,d⟩ := surplus (old_pad (m+(r+1)+1) g)
  refine ⟨_,f,fun x => ?_⟩
  obtain ⟨w,v⟩ := d x
  have z := merge (Added.same ((ending _ _ _ _ _ w).trans (t x))) v
  rw [Nat.zero_add,Nat.add_comm i] at z
  exact remove _ _ z

theorem reduce_more (h : Has (rule m (j+1) (r+1)) n (i+(count m (j+1) r+1))) :
    Has (rule m (j+1) (r+1)) n i := by
  obtain ⟨b,g,t⟩ := h
  obtain ⟨a,f,d⟩ := surplus (old_pad (m+r+1) g)
  refine ⟨_,f,fun x => ?_⟩
  obtain ⟨w,v⟩ := d x
  have z := merge (Added.push (Added.same (t x))
    (Conv.ap (ending m (j+1) r b x w) (.refl x))) v
  rw [Nat.add_comm i,Nat.add_comm 1] at z
  exact remove _ _ z

theorem universal (h : Has (rule m (j+1) (r+1)) n d) (large : r+2 < (j+1)*d)
    (t : Nat) : Has (rule m (j+1) (r+1)) n t := by
  let P := Has (rule m (j+1) (r+1)) n
  let i := (j+1)*d-(r+3)
  have inc (k : Nat) (v : P k) : P (k+(i+1)) := increase h v (by unfold i; omega)
  have s : SingleShift.Period P (count m (j+1) r) :=
    (SingleShift.both (q := (j+1)*(m+r)+(r+1)) inc (fun _ => reduce)).2
  have l : SingleShift.Period P (count m (j+1) r+1) :=
    (SingleShift.both inc (fun _ => reduce_more)).2
  have period : SingleShift.Period P 1 := by
    intro k
    have e := s (k+1)
    rw [show k+1+count m (j+1) r = k+(count m (j+1) r+1) by omega] at e
    exact e.symm.trans (l k)
  induction t with
  | zero => exact (period 0).mp (start _ _)
  | succ _ ih => exact (period _).mpr ih

end FrontierResearch.SingleSurplus

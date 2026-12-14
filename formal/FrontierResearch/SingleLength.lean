import FrontierResearch.SingleSeries

/-! Count arguments without making any assumption on the arguments
themselves. Conversion is allowed between successive applications. -/
namespace FrontierResearch.SingleLength
open T SingleWire SingleSeries

inductive Added (x : T n) : Nat → T n → Prop
  | same {y} : Conv y x → Added x 0 y
  | push {i y z a} : Added x i y → Conv z (y ⬝ a) → Added x (i+1) z

variable {x y z : T n}

theorem before (h : Added x i y) (e : Conv z y) : Added x i z := by
  cases h with
  | same v => exact .same (e.trans v)
  | push r v => exact .push r (e.trans v)

theorem merge (h : Added x i y) (e : Added y j z) : Added x (i+j) z := by
  induction e with
  | same v => exact before h v
  | push _ v ih => exact .push ih v

theorem strip (h : Added x (i+1) y) : ∃ a, Added (x ⬝ a) i y := by
  induction i generalizing y with
  | zero =>
    cases h with
    | push r e =>
      cases r with
      | same v => exact ⟨_,.same (e.trans (.ap v (.refl _)))⟩
  | succ i ih =>
    cases h with
    | push r e =>
      obtain ⟨a,d⟩ := ih r
      exact ⟨a,.push d e⟩

theorem cancel (d i : Nat) (h : Added (pad d x) (d+i) y) : Added x i y := by
  induction d with
  | zero => rw [Nat.zero_add] at h; exact h
  | succ d ih =>
    rw [Nat.succ_add] at h
    obtain ⟨a,r⟩ := strip h
    have v := merge (Added.same (k_two (pad d x) a)) r
    rw [Nat.zero_add] at v
    exact ih v

theorem zero (h : Added x 0 y) : Conv y x := by cases h with | same a => exact a

theorem pad_add (d i : Nat) (x : T n) : pad (d+i) x = pad d (pad i x) := by
  induction d with
  | zero => rw [Nat.zero_add]; rfl
  | succ d ih => rw [Nat.succ_add,pad_succ,pad_succ _ d,ih]

theorem remove (d i : Nat) (h : Added (pad (d+i) x) d y) : Conv y (pad i x) := by
  rw [pad_add] at h
  exact zero (cancel d 0 h)

def Increases (a : T n) (d : Nat) := ∀ x, Added x d (a ⬝ x)
def Wraps (a : T n) (d : Nat) := ∀ x, Conv (a ⬝ x) (pad d x)

theorem many (h : Increases x d) (y : T n) (j : Nat) : Added y (j*d) (iter x y j) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact .same (.refl _)
  | succ j ih => rw [Nat.succ_mul]; exact merge ih (h _)

theorem nested (h : Wraps x d) (y : T n) (j : Nat) :
    Conv (iter x y j) (pad (j*d) y) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact .refl _
  | succ j ih =>
    rw [Nat.succ_mul,Nat.add_comm (j*d),pad_add,iter_succ]
    refine (h _).trans ?_
    suffices ∀ i, Conv (pad i (iter x y j)) (pad i (pad (j*d) y)) from this d
    intro i
    induction i with
    | zero => exact ih
    | succ _ r => exact .ap (.refl _) r

theorem extend (h : ∀ a, Added y i (x ⬝ a)) (m : Nat) (b t : T n) :
    Added y (i+m) (list x b m ⬝ t) := by
  induction m generalizing t with
  | zero => exact h _
  | succ m ih => exact .push (ih b) (.refl _)

theorem stack (m j l : Nat) (a y s : T n) :
    ∃ z, Added y ((l+1)*(m+1)) z ∧
      Conv (iter (u (rule m j) ⬝ a) y (l+1) ⬝ s) (z ⬝ a) := by
  induction l generalizing s with
  | zero =>
    rw [Nat.one_mul,Nat.add_comm m 1]
    exact ⟨_,extend (fun _ => .push (.same (.refl _)) (.refl _)) m a (iter a s j),
      act m j a y s⟩
  | succ l ih =>
    let w := iter (u (rule m j) ⬝ a) y (l+1)
    have v (p : T n) : Added y ((l+1)*(m+1)+1) (w ⬝ p) := by
      obtain ⟨z,r,e⟩ := ih p
      exact .push r e
    rw [Nat.succ_mul (l+1),show (l+1)*(m+1)+(m+1) = (l+1)*(m+1)+1+m by omega]
    exact ⟨_,extend v m a (iter a s j),act m j a w s⟩

def block (m j : Nat) (a : T n) := call m j (u (rule m j) ⬝ a) k

theorem block_act (m j : Nat) (a y : T n) :
    Conv (block m j a ⬝ y) (iter (u (rule m j) ⬝ a) y j) :=
  (run _ _ _ _ _).trans (k_two _ _)

theorem block_linear (m j : Nat) :
    Context (rule m j) (block m j : T (n+1) → T (n+1)) :=
  .right (old_pad m (old_k _)) (.left (old_u _) (.left (old_u _) .hole))

theorem stock (m j : Nat) (x a s : T n) :
    ∃ z, Added x ((j+1)*(m+1)) z ∧ Conv (block m (j+1) a ⬝ x ⬝ s) (z ⬝ a) := by
  obtain ⟨z,h,e⟩ := stack m (j+1) j a x s
  exact ⟨z,h,(Conv.ap (block_act _ _ _ _) (.refl _)).trans e⟩

theorem simple_k (n : Nat) : Wraps (k : T n) 1 := fun _ => .refl _

theorem initial (m j : Nat) :
    Increases (call m (j+1) k (block m (j+1) k) : T n) ((j+1)*m+1) := by
  intro x
  obtain ⟨z,h,e⟩ := stock m j (pad (j+1) x) k k
  rw [Nat.mul_succ,Nat.add_comm ((j+1)*m)] at h
  exact .push (cancel (j+1) ((j+1)*m) h) ((run _ _ _ _ _).trans e)

end FrontierResearch.SingleLength

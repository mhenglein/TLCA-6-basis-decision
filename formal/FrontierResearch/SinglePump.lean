import FrontierResearch.SingleNet

/-! Amplify one inert-stack trace. The extra operands of a call may
depend on either program or on the input, with no uniformity condition. -/
namespace FrontierResearch.SinglePump
open T SingleWire SingleLength SingleNet
open SingleSeries (pad iter)
open SingleDepth (target)
open TriadRows (Row)
open LastBlock (basis)

structure Kit (c : Row) (j r : Nat) where
  call : T 1 → T 1 → T 1
  ready : ∀ {a b}, Old c a → Old c b → Exposes c (call a b)
  run : ∀ a b x, Added (b ⬝ iter a x j) r (call a b ⬝ x)

def Deep (c : Row) := ∀ D, ∃ d, D ≤ d ∧ Represents (basis c) (target d)

variable {c : Row} {j r : Nat} {a b : T 1}

theorem old_call (w : Kit c j r) (h : Old c a) (g : Old c b) : Old c (w.call a b) := by
  obtain ⟨_,t,e,_⟩ := w.ready h g
  exact ⟨_,t,e⟩

theorem represent (h : Exposes c a) (e : Wraps a d) : Represents (basis c) (target d) := by
  obtain ⟨q,t,v⟩ := close_under h (e _)
  have s := Last.closed (.tail _ (.head _)) t
  have z : (Last.shut : V 0 → T 0) = (fun i => var (id i)) := by funext i; cases i
  rw [z,sub_renaming,ren_id] at s
  exact ⟨_,s,v⟩

theorem gain (w : Kit c j r) (h : Action a (m+d) m)
    (e : Action b n m) (eq : j*d = r+g) : Action (w.call a b) (n+g) m := by
  intro x z v
  have p := merge (w.run a b x) v
  rw [show r+(n+g) = n+j*d by omega] at p
  exact repeat_act h j (lift e (j*d) p)

theorem grow (w : Kit c j r) (o : Old c a) (h : Action a (m+d) m)
    (eq : j*d = r+g) (i : Nat) :
    ∃ b, Old c b ∧ Action b (m+d+i*g) m := by
  induction i with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨_,o,h⟩
  | succ i ih =>
    obtain ⟨b,t,v⟩ := ih
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ⟨_,old_call w o t,gain w h v eq⟩

def fill (w : Kit c j r) (b : T 1) : Nat → T 1
  | 0 => b
  | i+1 => w.call k (fill w b i)

theorem old_fill (w : Kit c j r) (t : Old c b) (i : Nat) : Old c (fill w b i) := by
  induction i with
  | zero => exact t
  | succ _ ih => exact old_call w (old_k _) ih

theorem feed (w : Kit c j r) (b x : T 1) (i : Nat) :
    Added (b ⬝ pad (j*i) x) (r*i) (fill w b i ⬝ x) := by
  induction i generalizing x with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_zero]
    exact .same (.refl _)
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,pad_add]
    exact merge (ih (pad j x)) (w.run k _ x)

theorem project (w : Kit c j r) (o : Old c b) (p : 0 < i)
    (h : Action b (r*i) m) (e : j*i = m+d) : Represents (basis c) (target d) := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ p)
  | succ i =>
    apply represent (w.ready (old_k _) (old_fill w o i))
    intro x
    have v := h (feed w b x (i+1))
    rw [e] at v
    exact remove m d v

theorem deepen (w : Kit c j (r+1)) (pos : 1 ≤ j)
    (o : Old c a) (h : Action a n m) (large : r+1 < j*(n-m)) : Deep c := by
  let d := n-m
  let g := j*d-(r+1)
  let l := m+r*n
  have good : r+1 < j*d := large
  have dp : 0 < d := by
    cases e : d with
    | zero => rw [e,Nat.mul_zero] at good; omega
    | succ _ => exact Nat.zero_lt_succ _
  have gp : 1 ≤ g := by unfold g; omega
  have len : l+d = (r+1)*n := by
    rw [Nat.succ_mul]
    unfold l d
    omega
  have ext : Action a (l+d) l := by
    rw [len,Nat.succ_mul,Nat.add_comm (r*n)]
    exact lift h (r*n)
  intro D
  let i := n+(l+D)*g
  have ip : 0 < i := by unfold i; omega
  have bound : l+D ≤ j*i := by
    have p := Nat.mul_le_mul_left (l+D) gp
    have q := Nat.mul_le_mul_right i pos
    rw [Nat.mul_one] at p
    rw [Nat.one_mul] at q
    exact Nat.le_trans (Nat.le_trans p (Nat.le_add_left _ _)) q
  obtain ⟨b,t,e⟩ := grow w o ext (g := g) (by unfold g; omega) ((r+1)*(l+D))
  rw [len,Nat.mul_assoc,← Nat.mul_add] at e
  exact ⟨j*i-l,by omega,project w t ip e (by omega)⟩

theorem equivalence (w : Kit c j (r+1)) (pos : 1 ≤ j) :
    Deep c ↔ Beats c j (r+1) := by
  constructor
  · intro h
    obtain ⟨d,hp,s⟩ := h (r+2)
    have b := Nat.mul_le_mul_right d pos
    rw [Nat.one_mul] at b
    exact ⟨d,0,bare s,Nat.le_trans hp b⟩
  rintro ⟨_,_,p,t⟩
  obtain ⟨_,o,a⟩ := action p
  exact deepen w pos o a t

end FrontierResearch.SinglePump

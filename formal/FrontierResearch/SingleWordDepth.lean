import FrontierResearch.SingleSpelling

/-! Amplify one inert-operand probe. The weighted balance of each prefix pays for all applications even when intermediate arguments duplicate active terms. -/
namespace FrontierResearch.SingleWordDepth
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleBalance (Balanced)
open SinglePump (Deep)
open SingleNet (Action Beats)
open SingleDepth (target)
open LastBlock (basis)
variable {s : Spec} {a b x y : T 1}

theorem through (v : Action a (l+(i+1)) l) (h : Balanced w d)
    (e : Added (spell a x w) (l+(lefts w*i+d)) y) : Added x l y := by
  induction h with
  | start => rw [lefts,Nat.one_mul] at e; exact v e
  | @L w d _ ih =>
    rw [lefts,Nat.succ_mul,show l+(lefts w*i+i+(d+1)) = l+(i+1)+(lefts w*i+d) by omega] at e
    exact ih (SingleNet.lift v (lefts w*i+d) e)
  | @D w d _ ih =>
    have t := merge (Added.push (.same (.refl _)) (.refl _) :
      Added (spell a x w) 1 (spell a x w ⬝ a)) e
    rw [Nat.add_comm 1] at t
    exact ih t

theorem gain (h : Balanced s.w d) (v : Action a (l+(i+1)) l) (e : Action b n l)
    (eq : J s*i+d = R s+g) : Action (W s a b) (n+g) l := by
  intro x y u
  have t := merge (give s a b x) u
  rw [show R s+(n+g) = n+(J s*i+d) by omega] at t
  exact through v h (SingleNet.lift e (J s*i+d) t)

theorem grow (h : Balanced s.w d) (o : Old (row s) a) (v : Action a (l+(i+1)) l)
    (eq : J s*i+d = R s+g) (j : Nat) :
    ∃ b, Old (row s) b ∧ Action b (l+(i+1)+j*g) l := by
  induction j with
  | zero => rw [Nat.zero_mul];exact ⟨_,o,v⟩
  | succ j ih =>
    obtain ⟨b,t,u⟩ := ih
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact ⟨_,allowed o t,gain h v u eq⟩

def route (s : Spec) (b : T 1) : Nat → T 1
  | 0 => b
  | i+1 => W s k (route s b i)

theorem old (o : Old (row s) b) (i : Nat) : Old (row s) (route s b i) := by
  induction i with
  | zero => exact o
  | succ _ ih => exact allowed (old_k _) ih

theorem feed (h : Balanced s.w d) (b x : T 1) (i : Nat) :
    Added (b ⬝ pad (d*i) x) (R s*i) (route s b i ⬝ x) := by
  induction i generalizing x with
  | zero => rw [Nat.mul_zero,Nat.mul_zero];exact .same (.refl _)
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,pad_add]
    exact merge (before (ih _) (.ap (.refl _) (padK h x))) (give s k _ x)

theorem project (h : Balanced s.w d) (o : Old (row s) b) (p : 0 < i)
    (v : Action b (R s*i) l) (e : d*i = l+t) : Represents (basis (row s)) (target t) := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ p)
  | succ i =>
    apply SinglePump.represent (ready (old_k _) (old o i))
    intro x
    have u := v (feed h b x (i+1))
    rw [e] at u
    exact remove l t u

theorem deepen (h : Balanced s.w (d+1)) (o : Old (row s) a)
    (v : Action a n m) (large : D s+R s < J s*(n-m)) : Deep (row s) := by
  have j : J s = D s+(d+1) := weight h
  have t : 0 < n-m := by
    cases e : n-m with
    | zero => rw [e,Nat.mul_zero] at large;omega
    | succ => exact Nat.zero_lt_succ _
  let i := n-m-1
  have r : n-m = i+1 := by unfold i;omega
  rw [r,Nat.mul_succ] at large
  let g := J s*i+(d+1)-R s
  have gp : 1 ≤ g := by unfold g; omega
  let l := m+s.r*n
  have len : l+(i+1) = R s*n := by unfold R l;rw [Nat.succ_mul];omega
  have ext : Action a (l+(i+1)) l := by
    rw [len,R,Nat.succ_mul,Nat.add_comm (s.r*n)]
    exact SingleNet.lift v (s.r*n)
  intro B
  let u := n+(l+B)*g
  have up : 0 < u := by unfold u;omega
  have bound : l+B ≤ (d+1)*u := by
    have p := Nat.mul_le_mul_left (l+B) gp
    rw [Nat.mul_one] at p
    exact Nat.le_trans (Nat.le_trans p (Nat.le_add_left _ _)) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  obtain ⟨b,y,e⟩ := grow h o ext (g := g) (by unfold g;omega) (R s*(l+B))
  rw [len,Nat.mul_assoc,← Nat.mul_add] at e
  exact ⟨(d+1)*u-l,by omega,project h y up e (by omega)⟩

theorem criterion (h : Balanced s.w (d+1)) : Deep (row s) ↔ Beats (row s) (J s) (D s+R s) := by
  constructor
  · intro e
    obtain ⟨n,b,w⟩ := e (D s+R s+1)
    exact ⟨_,0,SingleNet.bare w,Nat.le_trans b (Nat.le_mul_of_pos_left _ (positive _))⟩
  rintro ⟨_,_,p,t⟩
  obtain ⟨a,o,v⟩ := SingleNet.action p
  exact deepen h o v t

theorem direct (h : Balanced s.w (d+1)) (e : R s < d+1) : Deep (row s) := by
  apply (criterion h).mpr
  have j : J s = D s+(d+1) := weight h
  exact ⟨1,0,SingleNet.bare (show Represents (basis (row s)) (target 1) from
    SinglePump.represent ⟨k,.atom (.tail _ (.head _)),rfl,_,.refl _⟩ (simple_k 1)),
    by rw [Nat.sub_zero,Nat.mul_one,j];omega⟩

end FrontierResearch.SingleWordDepth

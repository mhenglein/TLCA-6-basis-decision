import FrontierResearch.SingleWordPhase

/-! One calibrated phase suffices. Its coefficient stores an appender whose first two operands remove all remaining U layers, including the empty sequence. -/
namespace FrontierResearch.SingleWordAdjust
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWordStock (U)
open SingleWordList

open SingleWordPhase
open SingleWordStock (sigma powers)
open SingleWordShift (Reach)
open SingleLength (Added merge before)
variable {s : Spec} {a : T 1}

def arm (v : Setup s) : T 1 := iter (U s) (U s) v.j
def Headed (v : Setup s) (a : T 1) (q : Nat) :=
  ∀ x, Added (x ⬝ arm v ⬝ arm v) q (a ⬝ x)

theorem oldArm (v : Setup s) : Good s (arm v) := by
  unfold arm
  induction v.j with
  | zero => exact old_u _
  | succ i ih => exact old_ap (old_u _) ih

theorem adds (v : Setup s) (h : Headed v a q) : SingleLength.Increases a (2+q) :=
  fun _ => merge (SingleWordStock.two _ _ _) (h _)

theorem count (v : Setup s) (h : Headed v a q) :
    Gain s (pad (M s) a) (v.t+factor v+q+C s-1) := by
  intro x y
  have f := powers v.wide (sigma s v.w x) (U s) v.j
  have g := leading v x (pad (M s) a) y
  have e := select s (iter (U s) (sigma s v.w x) v.j) a (pad (M s) a)
  have u := SingleTail.shift e g
  have b := large v
  rw [show v.t+factor v+q+C s-1+1 = v.t+(2+factor v)+q+(C s-2) by omega]
  exact merge (merge (merge (v.sigma_adds x) f) (h _)) u

theorem front (v : Setup s) (h : Reach s 0 i) :
    ∃ a, Good s a ∧ Headed v a (J s*width s+D s-2+(i+R s)) := by
  obtain ⟨t,e,f⟩ := writesH v.wide (arm v) k
  let p := H s (arm v) k
  let l := arm v :: arm v :: t
  obtain ⟨a,o,g⟩ := h
  refine ⟨_,allowed (oldH (oldArm v) (old_k _)) o,fun x => ?_⟩
  obtain ⟨r,m⟩ := firstE p l s.w
  have d := sizeE p l s.w
  rw [m,List.length_append] at d
  change l.length = _ at e
  have l2 : l.length = t.length+2 := rfl
  have u := read f x s.w
  change Conv (spell p x s.w) (app x (emit p l s.w)) at u
  rw [m] at u
  have z : Added (x ⬝ arm v ⬝ arm v) (J s*width s+D s-2) (spell p x s.w) := by
    apply before _ u
    rw [e] at d
    rw [show J s*width s+D s-2 = (t ++ r).length by
      rw [List.length_append];unfold J D; omega]
    exact SingleList.count _ _
  exact merge z (merge (g _) (give s p a x))

theorem stretch (v : Setup s) :
    ∃ g : Nat × Nat, ∀ m i, i ≤ m → Reach s 0 (g.1 + m*g.2+i) := by
  obtain ⟨x,o⟩ := SingleWordShift.seed v.wide 0
  obtain ⟨b,f,w⟩ := SingleWordShift.step v.wide v.ends 0
  refine ⟨(x,b+1),?_⟩
  intro m i e
  change Reach s 0 (x+m*(b+1)+i)
  induction m generalizing i with
  | zero => rw [show i=0 by omega,Nat.zero_mul];exact o
  | succ m ih =>
    obtain ⟨j,k,q,h,rfl⟩ := sum m i e
    rw [Nat.succ_mul]
    match k with
    | 0 =>
      rw [show x+(m*(b+1)+(b+1))+(j+0) = x+m*(b+1)+j+(b+1) by omega]
      exact f _ (ih j q)
    | 1 =>
      rw [show x+(m*(b+1)+(b+1))+(j+1) = x+m*(b+1)+j+(b+2) by omega]
      exact w _ (ih j q)
    | _+2 => exfalso; omega

def extra (s : Spec) := C s-R s-1

structure Tuning (v : Setup s) where
  a : T 1
  q : Nat
  n : Nat
  valid : Good s a
  headed : Headed v a q
  eq : extra s+(v.t+factor v+q+C s-1) = (v.d+1)*(2*n+1)

def P {v : Setup s} (b : Tuning v) := pad (M s) b.a

theorem odd (p d : Nat) (h : d ≤ p) (e : 0 < d) :
    ∃ i l, i ≤ 2*d-1 ∧ p+i=d*(2*l+1) := by
  obtain ⟨i,l,u,r⟩ := congruence (2*d) (p-d) (by omega)
  refine ⟨i,l,by omega,?_⟩
  rw [Nat.mul_succ,← Nat.mul_assoc,Nat.mul_comm d 2]
  omega

theorem existsTuning (v : Setup s) : Nonempty (Tuning v) := by
  obtain ⟨⟨a,b⟩,f⟩ := stretch v
  let n := 2*(v.d+1)-1
  let q := J s*width s+D s-2+(a+n*b+R s)
  have j := weight v.balance
  have x := Nat.le_mul_of_pos_right (lefts s.w) (show 0 < M s from Nat.succ_pos _)
  have c : v.d+1 ≤ C s-1 := by unfold C SingleWordLoad.load;omega
  obtain ⟨i,l,h,t⟩ := odd (extra s+(v.t+factor v+q+C s-1)) (v.d+1) (by omega) (Nat.succ_pos _)
  obtain ⟨p,o,m⟩ := front v (f n i h)
  refine ⟨⟨p,_,l,o,m,?_⟩⟩
  unfold q at t
  dsimp only
  omega

theorem adjust {v : Setup s} (b : Tuning v) (x : T 1) (l : Terms)
    (e : l.length=extra s) :
    Conv (app (phase s (P b) (pad ((v.d+1)*(2*b.n+1)) x)) l) x := by
  have g := outside v
  have h : 1 ≤ l.length := by unfold extra at e;omega
  obtain ⟨y,t,rfl⟩ := SingleDeck.nonempty h
  rw [List.length_cons] at e
  have j := trigger (count v b.headed) (x := pad ((v.d+1)*(2*b.n+1)) x)
    (n := t.length) (SingleList.count _ (y :: t))
  rw [e,b.eq] at j
  exact SingleTail.finish j

end FrontierResearch.SingleWordAdjust

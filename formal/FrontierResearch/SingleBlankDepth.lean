import FrontierResearch.SingleBlankPeel

/-! Adjacent increases and a single deep projection give every depth. The two possible endings yield delayed exchange. -/
namespace FrontierResearch.SingleBlankDepth
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleOneLoad (C)
open SingleOneTail (Route base)
open SingleSeries (list old_pad)
open SingleMany (first more operands carry)
open SingleBalance (Balanced)
open SingleHot (HasD)
open SingleTail (shift)

open SingleBlankBase (Layers Scope Data B eval rank encode count noLead low)
variable {s : Spec} {v : Layers} {w : Word} {a p x y z u : T n}

open SingleBlankTrigger (Acts cost fire basic trigger single range scale)

open SingleBlankLayer (acts inc width)

open SingleBlankChoice (selectAt forward fixed gain leading seed tip oldForward oldAt)

open SingleBlankPeel (phase small arg oldArg)
open SingleWordChain (Known All Delay)
open SinglePump (Deep)

open SingleWordShift (Reach down)
open SingleOneDelay (Link join one)
open SingleWordPhase (sum congruence)

theorem initial (c : Scope s) (n : Nat) : Reach s n (C s+1+R s+s.r) := by
  let a := U s (n := n+1) ⬝ k
  have o : Old (row s) a := old_ap (old_u _) (old_k _)
  refine ⟨_,allowed o o,fun x => ?_⟩
  have f := SingleBlankTrigger.on (basic c k) (give s a a x) (Nat.succ_pos _)
  have g := SingleBlankTrigger.send (basic c k) f (by have := c.r;omega)
  rw [scale c] at g
  rw [show C s+1+R s+s.r=C s+(R s+R s) by unfold R;omega]
  exact g

def step (v : Data s) := small v+R s+s.r

theorem up (v : Data s) (j : Nat) (e : j ≤ 1) :
    ∀ i, Reach s n i → Reach s n (i+(step v+1+j)) := by
  let p := forward s (arg v j (n := n+1))
  have w : Old (row s) p := oldForward (oldArg v _ _)
  rintro i ⟨a,o,f⟩
  refine ⟨_,allowed (old_u _) (allowed w o),fun x => ?_⟩
  let y := spell (U s) x s.w
  have t := merge (f _) (merge (give s p a y) (give s (U s) (W s p a) x))
  rw [show i+(R s+R s)=i+R s+s.r+1 by unfold R;omega] at t
  obtain ⟨z,r⟩ := strip t
  rw [show i+(step v+1+j) = small v+j+1+(i+R s+s.r) by unfold step;omega]
  exact merge (SingleBlankPeel.up v e x z) r

theorem all (v : Data s) (u : Deep (row s)) : All s := by
  have e := SingleOneDepth.consecutive (step v) (up v 0 (by decide)) (up v 1 (by decide))
    (down v.balance u 0) (initial v.toScope 0)
  exact fun t => SingleDepth.supply (SingleOneDepth.depths v.balance u e t) 2

theorem left (v : Data s) (e : s.w = .L w) (u : All s) (l : Nat) : Delay s l := by
  refine SingleOneDelay.delayed v.balance u v.counts.1 ?_ l
  intro x a y
  rw [← scale v.toScope,e]
  obtain ⟨t,r,b⟩ := SingleBlankTrigger.tailL v.toScope w a (pad (cost (.L w) (R s)) x) y
  exact b.trans (.ap (SingleTail.finish r) (.refl _))

theorem tower (v : Data s) (j : Nat) : Link s (pad ((v.d+1)*j)) (j*R s) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_mul]
    exact fun o => ⟨_,o,fun x => .same (.refl _)⟩
  | succ j ih =>
    rw [Nat.mul_succ,Nat.succ_mul j (R s)]
    intro b o
    obtain ⟨p,e,r⟩ := join (one (s := s) (old_k _)) ih o
    refine ⟨p,e,fun x => ?_⟩
    rw [pad_add]
    exact shift (.ap (.refl _) (SingleTail.pad_conv (padK v.balance x) _)) (r x)

theorem tune (v : Data s) (e : s.w = .D (.L w)) (m i : Nat) (a : i ≤ m) :
    ∃ f, Link s f (m*(R s+R s)) ∧ ∀ x, Added x (m*small v+i) (f x) := by
  induction m generalizing i with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_mul,show i=0 by omega]
    exact ⟨id,fun o => ⟨_,o,fun x => .same (.refl _)⟩,fun x => .same (.refl _)⟩
  | succ m ih =>
    obtain ⟨j,k,g,h,rfl⟩ := sum m i a
    obtain ⟨f,r,d⟩ := ih j g
    let p := arg v k (n := 3)
    have o := oldForward (oldArg v k 2)
    have t : Link s (phase s p) (R s+R s) :=
      join (one (old_u _)) (one o)
    rw [Nat.succ_mul,Nat.succ_mul m (small v),
      show m*small v+small v+(j+k) = small v+k+(m*small v+j) by omega]
    exact ⟨_,join t r,fun x => merge (SingleBlankPeel.whole v e h x) (d _)⟩

theorem right (v : Data s) (e : s.w = .D (.L w)) (u : All s) (l : Nat) : Delay s l := by
  intro a o
  obtain ⟨i,j,h,b⟩ := congruence (v.d+1) (C s-1+v.d*small v) (Nat.succ_pos _)
  obtain ⟨f,k,r⟩ := tune v e v.d i (Nat.le_of_lt_succ h)
  let n := R s+(v.d*(R s+R s)+j*R s)
  obtain ⟨c,t,d⟩ := u (n+l)
  obtain ⟨p,y,g⟩ := join (join (tower v j) k) (one (old_ap (old_u _) o)) t
  refine ⟨p,y,fun {x z} q => ?_⟩
  obtain ⟨b',m,a'⟩ := SingleBlankTrigger.tailD v.toScope e a (f (pad ((v.d+1)*j) x))
  have last := merge (r _) m
  rw [Nat.add_comm _ (C s-1),← Nat.add_assoc,b] at last
  have first := SingleTail.finish (shift (d _) (merge (g x) q))
  exact first.trans (a'.trans (.ap (SingleTail.finish last) (.refl _)))

theorem delay (v : Data s) (u : All s) (l : Nat) : Delay s l := by
  rcases v.ending with ⟨_,e⟩|⟨_,e⟩
  · exact left v e u l
  exact right v e u l

end FrontierResearch.SingleBlankDepth

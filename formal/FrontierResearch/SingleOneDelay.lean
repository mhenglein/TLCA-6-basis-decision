import FrontierResearch.SingleOneDepth

/-! A terminal LD needs no trigger. Choose the padding residue using pairs of stages that increase the operand count by consecutive amounts. -/
namespace FrontierResearch.SingleOneDelay
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
variable {s : Spec}

open SingleOneLoad (C endL endD)
open SingleOneGain (Data small gains phase)
open SingleWordChain (Known All Delay)
open SingleWordPhase (sum congruence)
open SingleTail (shift)
open SingleBalance (Balanced)

theorem delayed (g : Balanced s.w d) (u : All s) (h : 2 ≤ J s)
    (tail : ∀ (x a y : T 3), Conv (spell (U s ⬝ a) (pad (C s) x) s.w ⬝ y) (x ⬝ a))
    (l : Nat) : Delay s l := by
  intro a o
  let z := R s+((J s-1)*R s+l)-1
  obtain ⟨b,q,f⟩ := u z
  obtain ⟨p,v,k⟩ := SingleWordChain.exchangePad g u h (allowed (old_ap (old_u _) o) q)
  refine ⟨p,v,fun {x y} t => ?_⟩
  have m := merge (give s (U s ⬝ a) b (pad (C s) x)) (merge (k x) t)
  rw [show R s+((J s-1)*R s+l) = z+1 by unfold z R;omega] at m
  obtain ⟨w,j⟩ := strip (cancel z 1 (shift (f _) m))
  exact (zero j).trans (tail x a w)

theorem left (v : Data s) (e : s.w = .L w) (u : All s) (l : Nat) : Delay s l := by
  refine delayed v.balance u (SingleOneTail.count v.hasD v.route).1 ?_ l
  intro x a y
  rw [C,e]
  obtain ⟨t,r,b⟩ := endL v.one w a (pad (load s (.L w)) x) y
  exact b.trans (.ap (SingleTail.finish r) (.refl _))

def Link (s : Spec) (f : T 3 → T 3) (j : Nat) :=
  ∀ {b}, Known s b → ∃ q, Known s q ∧ ∀ x, Added (b ⬝ f x) j (q ⬝ x)

theorem join (e : Link s f i) (h : Link s g j) :
    Link s (fun x => g (f x)) (j+i) := by
  intro b o
  obtain ⟨q,m,u⟩ := h o
  obtain ⟨p,v,d⟩ := e m
  exact ⟨p,v,fun x => merge (u _) (d x)⟩

theorem one (v : Known s a) : Link s (fun x => spell a x s.w) (R s) :=
  fun o => ⟨_,allowed v o,fun x => give s a _ x⟩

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
    obtain ⟨p,o,b⟩ := gains v k h 2
    have t : Link s (phase s p) (R s+R s) :=
      join (one (old_u _)) (one (old_ap (old_u _) o))
    rw [Nat.succ_mul,Nat.succ_mul m (small v),
      show m*small v+small v+(j+k) = small v+k+(m*small v+j) by omega]
    exact ⟨_,join t r,fun x => merge (b.2 e x) (d _)⟩

theorem right (v : Data s) (e : s.w = .D (.L w)) (u : All s) (l : Nat) : Delay s l := by
  intro a o
  obtain ⟨i,j,h,b⟩ := congruence (v.d+1) (C s-1+v.d*small v) (Nat.succ_pos _)
  obtain ⟨f,k,r⟩ := tune v e v.d i (Nat.le_of_lt_succ h)
  let n := R s+(v.d*(R s+R s)+j*R s)
  obtain ⟨c,t,d⟩ := u (n+l)
  obtain ⟨p,y,g⟩ := join (join (tower v j) k) (one (old_ap (old_u _) o)) t
  refine ⟨p,y,fun {x z} q => ?_⟩
  obtain ⟨b',m,a'⟩ := endD v.one e a (f (pad ((v.d+1)*j) x))
  have last := merge (r _) m
  rw [Nat.add_comm _ (C s-1),← Nat.add_assoc,b] at last
  have first := SingleTail.finish (shift (d _) (merge (g x) q))
  exact first.trans (a'.trans (.ap (SingleTail.finish last) (.refl _)))

theorem delay (v : Data s) (u : All s) (l : Nat) : Delay s l := by
  rcases SingleOneTail.ends v.route with ⟨_,e⟩|e|⟨_,e⟩
  · exact right v e u l
  · exact (v.hasD 0 e).elim
  · exact left v e u l

end FrontierResearch.SingleOneDelay

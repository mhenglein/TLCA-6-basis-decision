import FrontierResearch.SingleRackLayer

/-! Control the parity of the padding run while retaining a known number of arguments at the selector. -/
namespace FrontierResearch.SingleRackTuning
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}

open SingleRackLayer (Trigger fuel)
open SingleOneTail (term)
open SingleLength (Added merge Increases)
open SingleWordShift (Reach)
open SingleWordPhase (phase)
open SingleOneDepth (step)
variable {w : Word}

def initial (s : Spec) := C s+1+M s+s.r

theorem stretch (v : Data s) (m i : Nat) (h : i ≤ m) :
    Reach s 0 (initial s + m*(step v+1)+i) := by
  induction m generalizing i with
  | zero =>
    rw [show i=0 by omega,Nat.zero_mul]
    exact SingleOneDepth.seed v.one _
  | succ m ih =>
    obtain ⟨j,k,q,b,rfl⟩ := SingleWordPhase.sum m i h
    rw [Nat.succ_mul,show initial s+(m*(step v+1)+(step v+1))+(j+k) =
        initial s+m*(step v+1)+j+(step v+1+k) by omega]
    exact SingleOneDepth.up v _ b _ (ih j q)

def extra (s : Spec) := C s-R s

theorem bounds (v : Data s) : 1 ≤ extra s ∧ v.d+1 ≤ C s := by
  have e := weight v.balance
  have m : M s=1+R s := by have := v.one;unfold R M;omega
  have j := Nat.le_mul_of_pos_right (lefts s.w) (show 0 < M s from Nat.succ_pos _)
  have t := Nat.le_mul_of_pos_left (M s) (positive s.w)
  unfold extra C load
  constructor <;> omega

structure Tune (v : Data s) where
  q : T 1
  j : Nat
  n : Nat
  valid : Good s q
  triggered : Trigger q j
  exactLength : ∀ (x : T 1) (l : Terms), l.length=extra s →
    Conv (app (phase s (pad (M s) q) (pad ((v.d+1)*(2*n+1)) x)) l) x

def P {v : Data s} (b : Tune v) := pad (M s) b.q

theorem tune (v : Data s) (e : s.w=.L w) : Nonempty (Tune v) := by
  have b := v.route
  rw [e] at b
  obtain ⟨g,r⟩ := SingleRackLayer.lifted v.one b
  obtain ⟨h,t⟩ := bounds v
  have j := SingleOneGain.large v
  let m := 2*(v.d+1)-1
  let i := initial s+m*(step v+1)
  have u : v.d+1 ≤ extra s+C s+g-2+v.t+i := by unfold i initial;omega
  obtain ⟨k,n,z,o⟩ := SingleWordAdjust.odd _ _ u (Nat.succ_pos _)
  obtain ⟨a,f,l⟩ := stretch v m k z
  obtain ⟨q,j',w',p,d⟩ := r f l
  refine ⟨⟨q,j',n,w',p,?_⟩⟩
  intro x l' c
  obtain ⟨y,L,rfl⟩ := SingleDeck.nonempty (l := l') (by omega)
  rw [List.length_cons] at c
  let X := pad ((v.d+1)*(2*n+1)) x
  let Y := term s s.w X
  let Q := pad (M s) q
  have eq : Y = term s (.L w) X := by unfold Y;rw [e]
  have stock := SingleOneLoad.stock v.one s.w Q Y y
  have start := merge stock (SingleList.count _ L)
  rw [eq] at start
  change Added _ (C s+L.length) _ at start
  have fin := SingleOneRamp.final l (by omega) (d X _ (by omega) start)
  have a' := merge (v.adds X) fin
  change Added X (v.t+(C s+L.length+g-1+(i+k))) _ at a'
  rw [show v.t+(C s+L.length+g-1+(i+k))=(v.d+1)*(2*n+1) by omega] at a'
  rw [← eq] at a'
  exact SingleTail.finish a'

structure End (s : Spec) where
  v : Data s
  two : 2 ≤ R s
  w : Word
  last : s.w=.L w
  b : Tune v
  arm : T 1
  spent : Nat
  old : Good s arm
  leave : ∀ x y : T 1, Added (term s w x ⬝ arm) (fuel s) y → Added x spent y

theorem existsEnd (v : Data s) (h : 2 ≤ R s) (e : s.w=.L w) : Nonempty (End s) := by
  obtain ⟨b⟩ := tune v e
  have r := v.route
  rw [e] at r
  obtain ⟨p,l,o,d⟩ := SingleRackLayer.exitAt v.one r (fun x => v.adds x)
  exact ⟨⟨v,h,w,e,b,p,l,o,d⟩⟩

end FrontierResearch.SingleRackTuning

import FrontierResearch.SingleFinalDecision

/-! When the total is one the mixed part is an A followed by any number of LD layers. Basic equations for one leading and one trailing copy. -/
namespace FrontierResearch.SingleDualBase
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}

open SingleOneTail (Route term base)
open SingleBalance (Balanced)
open SingleWordList (H oldH runW)
open SingleSeries (old_pad)
open SingleLength (Added merge)
variable {a0 : Option Word} {w : Word}

inductive Tail : Option Word → Word → Prop
  | start : Tail none .start
  | resume {v} : Tail (some v) (.L (.D (.D v)))
  | both {i v} : Tail i v → Tail i (.D (.L v))

theorem positiveTail (h : Route a0 w) (b : Balanced w d) : 1 ≤ d := by
  induction h generalizing d with
  | start => cases b;exact Nat.le_refl _
  | resume | single => cases b;omega
  | both _ ih =>
    cases b with
    | D t => cases t with | L t => exact ih t

theorem tail (h : Route a0 w) (b : Balanced w 1) : Tail a0 w := by
  induction h with
  | start => exact .start
  | resume => exact .resume
  | single q =>
    cases b with
    | L t => have := positiveTail q t;contradiction
  | both _ ih =>
    cases b with
    | D t => cases t with | L t => exact .both (ih t)

structure Case (s : Spec) where
  v : Data s
  r : s.r=0
  b : Balanced s.w 1
  shape : Tail v.a s.w

def lastD : Word → Bool
  | .D _ => true
  | _ => false

theorem ends (d : Case s) :
    (lastD s.w=false ∧ ∃ v, s.w=.L (.D (.D v))) ∨
    (lastD s.w=true ∧ ∃ v, s.w=.D (.L v)) := by
  have m : ∀ {a0 w}, Tail a0 w →
      w=.start ∨ (∃ v, w=.L (.D (.D v))) ∨ ∃ v, w=.D (.L v) := by
    intro a0 w h
    cases h with
    | start => exact .inl rfl
    | resume => exact .inr (.inl ⟨_,rfl⟩)
    | both => exact .inr (.inr ⟨_,rfl⟩)
  rcases m d.shape with e|⟨w,e⟩|⟨w,e⟩
  · exact (d.v.hasD 0 e).elim
  · exact .inl ⟨by rw [e];rfl,_,e⟩
  · exact .inr ⟨by rw [e];rfl,_,e⟩

theorem endsL (d : Case s) (h : lastD s.w=false) : ∃ u, s.w=.L (.D (.D u)) := by
  rcases ends d with v|⟨t,_⟩
  · exact v.2
  rw [t] at h;contradiction

theorem endsD (d : Case s) (h : lastD s.w=true) : ∃ u, s.w=.D (.L u) := by
  rcases ends d with ⟨t,_⟩|v
  · rw [t] at h;contradiction
  exact v.2

theorem counts (d : Case s) : 2 ≤ J s ∧ 1 ≤ D s := SingleOneTail.count d.v.hasD d.v.route

theorem R1 (d : Case s) : R s=1 := by rw [R,d.r]
theorem M2 (d : Case s) : M s=2 := by rw [M,d.r,d.v.one]
theorem B3 (d : Case s) : B s=3 := by rw [B,M2 d,R1 d]
theorem total (d : Case s) : C s=J s*2+D s := by rw [C,load,M2 d];rfl

def sizeH (s : Spec) := C s+3
def cost (s : Spec) := J s*sizeH s+D s

theorem low (d : Case s) : 8 ≤ sizeH s ∧ 5 ≤ C s ∧ 17 ≤ cost s := by
  obtain ⟨a,b⟩ := counts d
  have e := Nat.mul_le_mul_right (sizeH s) a
  have q := total d
  unfold cost
  unfold sizeH at *
  constructor
  · omega
  exact ⟨by omega,by omega⟩

theorem fire (d : Case s) (a b x : T 1) :
    Conv (U s ⬝ a ⬝ b ⬝ x) (b ⬝ a ⬝ spell a x s.w ⬝ a) := by
  have h := SingleRackStart.slot d.v.one a b x
  rw [R1 d] at h
  exact h

theorem run (d : Case s) (a b x : T 1) :
    Conv (W s a b ⬝ x) (b ⬝ spell a x s.w ⬝ a) := by
  have h := runW s a b x
  rw [R1 d] at h
  exact h

theorem seed (d : Case s) (x p q : T 1) :
    Conv (H s p q ⬝ x)
      (spell (U s ⬝ p) x s.w ⬝ q ⬝ spell q (U s ⬝ p) s.w ⬝ q) :=
  (run d _ _ _).trans (fire d _ _ _)

theorem fixed (d : Case s) (p q : T 1) :
    ∃ t : Terms, (p :: t ++ [q]).length=sizeH s ∧ Writes (H s p q) (p :: t ++ [q]) := by
  obtain ⟨r,i,h⟩ := SingleRackStart.stock d.v.one s.w p q
  refine ⟨r ++ [spell q (U s ⬝ p) s.w],?_,fun x => ?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,sizeH,C,i]
  rw [append,← List.cons_append,append]
  exact (seed d x p q).trans (.ap (.ap (h _) (.refl _)) (.refl _))

end FrontierResearch.SingleDualBase

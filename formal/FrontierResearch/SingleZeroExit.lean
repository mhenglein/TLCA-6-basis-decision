import FrontierResearch.SingleZeroReturn

/-! The exit selects the marked prefix near the end of the response. Its cost includes the slots left by the stripped prefix. -/
namespace FrontierResearch.SingleZeroExit
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordList (Good)
open SingleBlankBase (Layers eval)
open SingleSeries (old_pad)
open SingleLength (Added merge before)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleOneTail (base)
open SingleBlankChoice (forward selectAt oldAt oldForward)
variable {v : Layers}
open SingleZeroFrame (Frame H index payload late)
variable {b : Frame s}
open SingleBlankChoice (gain)

def rest (b : Frame s) := H b-index b-1
def stop (b : Frame s) : T 1 := match b.layers with
  | none => k
  | some v => forward s (selectAt s (pad s.r k) v)

def debt (b : Frame s) := b.d.t + match b.layers with
  | none => rest b-1
  | some v => R s+(rest b-1)+gain s v-2+1

theorem old (b : Frame s) : Good s (stop b) := by
  unfold stop
  split
  · exact old_k _
  exact oldForward (oldAt (old_pad _ (old_k _)) _)

theorem exit (h : Added (stop b ⬝ payload b x) (rest b) z) :
    Added x (debt b) z := by
  have m : 3 ≤ rest b := by have := late b;unfold rest;omega
  unfold stop payload at h
  unfold debt
  rw [show rest b=rest b-1+1 by omega] at h
  cases e : b.layers with
  | none =>
    rw [e] at h
    obtain ⟨y,g⟩ := SingleLength.strip h
    exact merge (b.d.adds _) (SingleTail.shift (k_two _ y) g)
  | some v =>
    rw [e] at h
    obtain ⟨y,g⟩ := SingleLength.strip h
    have q := SingleZeroPeel.supply b.d.toScope (selectAt s (pad s.r k) v)
      (eval s (base s b.d.a x) v) y
    rw [repeated] at q
    have t := merge (before (SingleMany.operands _ _ _) q) g
    have u := b.d.r
    have f := SingleBlankPeel.peel b.d.toScope v t (by omega)
    have a := SingleBlankPeel.finish (j := 1) b.d.toScope (by decide) (by omega) f
    exact merge (b.d.adds _) a

def skip (b : Frame s) (n : Nat) := n-b.a-2+index b-1

structure Gate (b : Frame s) where
  g : T 1
  list : Terms
  old : Good s g
  appends : Writes g list
  length : b.a+2 ≤ list.length
  atExit : Hit list b.a (pad (skip b list.length) (stop b))

theorem choose (b : Frame s) : Nonempty (Gate b) := by
  obtain ⟨n,a,k⟩ := SingleZeroPrescribe.fill b.d (b.a+2)
  obtain ⟨g,t,o,w,m,r⟩ := k (fun _ => pad (skip b n) (stop b)) (fun _ => old_pad _ (old b))
  rw [← m] at a r
  exact ⟨⟨g,t,o,w,a,r _ (by omega)⟩⟩

end FrontierResearch.SingleZeroExit

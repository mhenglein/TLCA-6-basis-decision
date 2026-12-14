import FrontierResearch.SingleUnitShortReset

/-! Each of the six resets swaps states. An even number of controls leaves the long state ready to exit. -/
namespace FrontierResearch.SingleUnitAction
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordList (Good)
open SingleSoleBase (P)
open SingleSoleFire (one)
open SingleSeries (old_pad)
open SingleLength (Added merge before)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case oldBp bpAct)
open SingleUnitFlow (Valid padding)
open SingleUnitFrame (Frame cost)
variable {b : Frame s}
open SingleUnitTable (q)
open SingleUnitLayout (Layout)
variable {d : Layout b}
open SingleUnitApply (Control)
open SingleUnitFlow (same valid)
open SingleUnitStart (Initial)
open SingleUnitSwitch (other G)
open SingleUnitLong (output)
open SingleUnitLongReset (gate exit)
open SingleUnitSwitch (toLong toShort)

theorem left (d : Layout b) (x : T 1) (h : Control d a) :
    Conv (G s (Initial d x) ⬝ a) (G s (other d x)) := by
  apply Conv.trans _ (toLong d x)
  rcases h with rfl|rfl|⟨p,rfl⟩
  · exact SingleUnitShortReset.atK d x
  · exact SingleUnitShortReset.atU d x
  exact SingleUnitShortReset.atH d x p

theorem right (d : Layout b) (x : T 1) (h : Control d a) :
    Conv (G s (other d x) ⬝ a) (G s (Initial d x)) := by
  obtain ⟨_,v⟩ := output d x
  apply Conv.trans _ (toShort d x)
  rcases h with rfl|rfl|⟨p,rfl⟩
  · exact SingleUnitLongReset.atK v
  · exact SingleUnitLongReset.atU v
  exact SingleUnitLongReset.atH v p

theorem resetAll {l : Terms} (h : Valid (Control d) l) (e : l.length%2=0) (x : T 1) :
    Conv (app (G s (other d x)) l) (G s (other d x)) := by
  match l with
  | [] => exact .refl _
  | [_] => contradiction
  | a::v::l =>
    have g : Valid (Control d) l := fun y u => h y (.tail _ (.tail _ u))
    have q := (Conv.ap (right d x (h a (.head _))) (.refl v)).trans
      (left d x (h v (.tail _ (.head _))))
    rw [List.length_cons,List.length_cons] at e
    exact (lift q l).trans (resetAll g (by omega) x)

theorem emitGate (b : Frame s) (x : T 1) :
    Added x (P s) (spell (gate b) x s.w) := by
  have u := SingleSolePut.spellUp (a := gate b) (i := 1)
    (fun y => .push (.same (.refl _)) (bpAct b.c _ y)) x s.w
  rw [Nat.mul_one] at u
  exact u

theorem action (d : Layout b) (m : Nat) :
    ∃ p n, Good s p ∧ m ≤ n ∧ SingleNet.Action p n (P s) := by
  obtain ⟨p,l,o,h,r⟩ := SingleUnitStart.program d
  let n := m+(l.length+cost b+m)%2
  let j := cost b+n
  obtain ⟨a,f,u⟩ := padding b.c j o
  have e : (l++copies (k : T 1) j).length%2=0 := by
    rw [List.length_append,size];unfold j n;omega
  have og : Good s (gate b) := oldBp (old_pad _ (old_k _))
  refine ⟨_,n,allowed og f,Nat.le_add_right _ _,?_⟩
  intro x y t
  let X := pad j (spell (gate b) x s.w)
  have v := (u (spell (gate b) x s.w)).trans (SingleList.take (r X) _)
  have w := v.trans ((lift (toLong d X) _).trans
    (resetAll (valid h (same (.inl rfl) j)) e X))
  have k := SingleWordList.runW s (gate b) a x
  rw [one b.c.d] at k
  obtain ⟨_,g⟩ := output d X
  have q := before (exit g) (k.trans (.ap w (.refl _)))
  exact before (emitGate b x) (SingleTail.finish (merge q t))

theorem deep (c : Case s) : SinglePump.Deep (row s) := by
  obtain ⟨b⟩ := SingleUnitFrame.make c
  obtain ⟨d⟩ := SingleUnitLayout.make b
  obtain ⟨p,n,o,h,t⟩ := action d (P s+D s+R s+1)
  have q : D s+R s < J s*(n-P s) :=
    Nat.le_trans (show D s+R s+1 ≤ n-P s by omega)
      (Nat.le_mul_of_pos_left _ (positive _))
  exact SingleWordDepth.deepen c.d.balance o t q

end FrontierResearch.SingleUnitAction

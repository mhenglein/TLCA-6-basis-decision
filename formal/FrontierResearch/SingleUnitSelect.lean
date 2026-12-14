import FrontierResearch.SingleUnitLongReset

/-! A shared two-input action of the receiver. The low selector may reach the first entry K at LLD. -/
namespace FrontierResearch.SingleUnitSelect
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (rank)
open SingleSoleBase (P)
open SingleSoleFire (fire)
open SingleLength (Added)
open SingleSpot (Hit Last)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case bpAct)
open SingleUnitFrame (Frame A Z I Ypos skipR places)
variable {b : Frame s}
open SingleUnitTable (q B recvr start yEntry YTable)
open SingleUnitEntries (firstY)
open SingleUnitSwitch (v0 G)
open SingleUnitLong (reset)

def Acts (s : Spec) (x : T 1) := Conv (spell (v0 s) x s.w) (pad (A s-P s) k)

theorem ordinary (c : Case s) : Acts s (start s) :=
  (SingleUnitSwitch.send c (start s)).trans
    (SingleSpot.extra (by rw [SingleUnitSwitch.size];unfold A;omega))

theorem tiny (c : Case s) (h : P s=3) : Acts s k := by
  have r : Conv (spell (v0 s) k s.w) (k ⬝ B s ⬝ B s ⬝ v0 s) := by
    rw [SingleUnitBase.minimal c h]
    exact .ap ((bpAct c _ _).trans (.ap (bpAct c _ _) (.refl _))) (.refl _)
  have v := r.trans ((Conv.ap (k_two _ _) (.refl _)).trans
    ((bpAct c (q s) (v0 s)).trans (bpAct c (B s) (q s))))
  exact v.trans (SingleSpot.extra (l := [B s])
    (by rw [List.length_cons,List.length_nil];unfold A;omega))

theorem selected (h : YTable b l) : ∃ a, Hit l (I s) a ∧ Acts s a := by
  rcases (places b.c).2.2 with ⟨e,f⟩|j
  · rw [e];exact ⟨_,firstY h,tiny b.c f⟩
  refine ⟨_,?_,ordinary b.c⟩
  have g := SingleBlankTrigger.range s
  have e := h (I s) (by unfold Z I A;omega)
  unfold yEntry Z Ypos A I at e
  unfold I at j
  simp (disch := omega) only [if_neg] at e
  exact e

theorem act (c : Case s) (v : Acts s x) (y : T 1) :
    Conv (recvr s ⬝ x ⬝ y) (pad (skipR s) k) := by
  have g := SingleBlankTrigger.range s
  let r := pad (A s-P s) (k : T 1)
  have a : Conv (recvr s ⬝ x) (G s r) :=
    (fire c.d (v0 s) (U s) x).trans (.ap (.ap (.refl _) v) (.refl _))
  have u : Added r (rank s+2) (spell r y s.w ⬝ B s ⬝ r) :=
    .push (.push (SingleSoleFire.single c.d r y) (.refl _)) (.refl _)
  have e : A s-P s=rank s+2+skipR s := by unfold skipR A;omega
  unfold r at u
  have f := u
  conv at f => arg 1;arg 1;rw [e]
  exact (Conv.ap a (.refl _)).trans ((SingleUnitShort.call c _ _).trans
    (SingleLength.remove _ _ f))

theorem land (c : Case s) (v : Acts s x) (h : Hit l i x)
    (p : Hit l j (pad m (recvr s))) (t : Last l z)
    (e : i+2+skipR s=j) (g : j+2+m+1=l.length) :
    Conv (app (pad i (recvr s)) l) (recvr s ⬝ z) := by
  have u := SingleDeck.discard (recvr s) l (d := i) (by omega)
  have a : Conv (app (recvr s) (l.drop i)) (app (pad (skipR s) k) (l.drop (i+2))) := by
    obtain ⟨r,w⟩ := h
    have q := congrArg List.length w
    rw [List.length_drop,List.length_cons] at q
    obtain ⟨y,t,rfl⟩ := SingleDeck.nonempty (l := r) (by omega)
    rw [← List.drop_drop,w]
    exact lift (act c v y) _
  exact (u.trans a).trans (reset (SingleSpot.cut p e)
    (SingleSpot.after t (by omega)) (by rw [List.length_drop];omega))

end FrontierResearch.SingleUnitSelect

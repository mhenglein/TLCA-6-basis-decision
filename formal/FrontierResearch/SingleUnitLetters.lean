import FrontierResearch.SingleUnitStart

/-! B and V consume the same word expansion, leaving exactly K U. Any pair of these two letters therefore cancels on the initial state. -/
namespace FrontierResearch.SingleUnitLetters
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad)
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (read)
open SingleSoleFire (fire)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case basic bpAct)
open SingleUnitFrame (Frame A Z Q bounds)
variable {b : Frame s}
open SingleUnitTable (q B start second backV)
open SingleUnitEntries (firstY nextY thirdY forB forV)
open SingleUnitLayout (Layout Y E writesY hitsE sizeX)
variable {d : Layout b}
open SingleUnitStart (Initial)

def Atom (s : Spec) (a : T 1) := a=B s ∨ a=SingleUnitTable.V s

theorem beginE (d : Layout b) (x : T 1) :
    ∃ l, E d x=k::second s::start s::l :=
  SingleRackConfig.firstThree (firstY (hitsE d x)) (nextY (hitsE d x)) (thirdY (hitsE d x))

theorem toB (d : Layout b) (x : T 1) : Conv (app (B s) (E d x)) (pad 1 (U s)) := by
  obtain ⟨l,e⟩ := beginE d x
  have u : Conv (app (B s) (E d x)) (app (q s) ((E d x).drop 2)) := by
    rw [e]
    exact lift ((Conv.ap (bpAct b.c (q s) k) (.refl _)).trans (k_two _ _)) (start s::l)
  have a := bounds b
  unfold Z at a
  have p := SingleSpot.cut (forB (hitsE d x)) (d := 2) (m := A s-2) (by unfold A;omega)
  apply u.trans
  exact SingleDualList.useMore p (n := Q b-A s-2)
    (by rw [List.length_drop,sizeX];unfold A at *;omega) (by omega)

theorem toV (d : Layout b) (x : T 1) : Conv (app (SingleUnitTable.V s) (E d x)) (pad 1 (U s)) := by
  obtain ⟨l,e⟩ := beginE d x
  let t := q s::(E d x).drop 3
  have u : Conv (app (SingleUnitTable.V s) (E d x)) (app (start s) t) := by
    unfold t;rw [e]
    exact lift ((Conv.ap ((Conv.ap (bpAct b.c (B s) k) (.refl _)).trans
      (k_two _ _)) (.refl _)).trans (bpAct b.c _ _)) l
  have a := bounds b
  unfold Z at a
  have p : Hit t (A s) (backV b) := by
    unfold t
    obtain ⟨r,h⟩ := forV (hitsE d x)
    refine ⟨r,?_⟩
    rw [show A s=A s-1+1 by unfold A;omega,List.drop_succ_cons,List.drop_drop,
      show 3+(A s-1)=A s+2 by unfold A;omega,h]
  exact u.trans (SingleDualList.useMore p (n := Q b-A s-4)
    (by unfold t;rw [List.length_cons,List.length_drop,sizeX];omega) (by omega))

theorem atom (c : Case s) (h : Atom s a) : ∃ v, Writes a [v] := by
  rcases h with rfl|rfl
  · exact ⟨_,basic c _⟩
  exact ⟨_,basic c _⟩

theorem pair (d : Layout b) (x : T 1) (h : Atom s a) (v : Atom s p) :
    Conv (Initial d x ⬝ a ⬝ p) (Initial d x) := by
  obtain ⟨y,w⟩ := atom b.c h
  have u : Conv (app p (E d x)) (pad 1 (U s)) := by
    rcases v with rfl|rfl
    · exact toB d x
    exact toV d x
  have q := (w (spell (Y d x) p s.w)).trans
    (.ap ((read (writesY d x) p s.w).trans u) (.refl y))
  exact (fire b.c.d (Y d x) a p).trans (.ap (q.trans (k_two _ _)) (.refl _))

end FrontierResearch.SingleUnitLetters

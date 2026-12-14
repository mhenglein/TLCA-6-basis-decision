import FrontierResearch.SingleZeroApply

/-! A partial U sends the first selector to the reserved position. Only the narrow startup needs a second selection in the final emitted list. -/
namespace FrontierResearch.SingleZeroReset
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers)
open SingleSpot (Hit)
open SingleDualList (Ends)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
variable {v : Layers}
open SingleZeroPeel (state)
open SingleZeroFrame (Frame W0 H I big wide)
variable {b : Frame s}
open SingleZeroList (start restore)
open SingleZeroEntries (high atI)
open SingleDualList (useLast useAgain)
open SingleZeroResponse (Response)
open SingleDualList (after further)
open SingleZeroApply (atSlot)

theorem atOrigin (r : Response b x f l) (p : T 1) :
    ∃ t, t.length=R s+1 ∧ Conv (app (U s ⬝ p) l) (app (start b) (t++l.drop 2)) := by
  have := wide b
  have := r.len
  exact atSlot b.d.toScope p (SingleZeroList.first r.table) (by omega)

theorem atIndex (e : t.length=R s+1) (h : Hit l (I b) z) :
    Hit (t++l.drop 2) b.a z := by
  have := high b
  apply SingleSpot.left t (SingleSpot.cut h (d := 2) (m := I b-2) (by omega))
  unfold I at *
  omega

theorem normal (r : Response b x f l) (e : t.length=R s+1) (h : b.n ≠ 2) :
    Conv (app (start b) (t++l.drop 2)) (state s f) := by
  have m := r.len
  have := wide b
  have := high b
  have g := atI r.table
  rw [if_neg h] at g
  have z := atIndex e g
  have v : Ends (l.drop 2) [f,f] :=
    after r.ends (by simp only [List.length_cons,List.length_nil];omega)
  exact useLast (j := H b-I b-4) z (further t v) (by
    rw [List.length_append,e,List.length_drop,List.length_cons,List.length_cons,List.length_nil]
    unfold I at *
    omega)

theorem twice (r : Response b x f l) (e : t.length=R s+1) (h : b.n=2) :
    Conv (app (start b) (t++l.drop 2)) (state s f) := by
  have j := high b
  have c := big b
  have k := wide b
  have m := r.len
  have w : R s=2 := by rcases b.mode with u|⟨u,_⟩;omega;exact u
  have g := atI r.table
  rw [if_pos h] at g
  have z := atIndex e g
  let i := b.a+2+(W0 b-I b+1)
  have eq : i=W0 b+4 := by unfold i I;omega
  have u : Hit (t++l.drop 2) i (restore b) :=
    SingleSpot.left t (SingleSpot.cut (r.back h) (d := 2) (m := W0 b+1) (by omega)) (by omega)
  have len : (t++l.drop 2).length=W0 b+b.N+3 := by
    rw [List.length_append,e,List.length_drop,m,H];omega
  have v : Ends (l.drop 2) [f,f] :=
    after r.ends (by simp only [List.length_cons,List.length_nil];omega)
  have q := useAgain (j := W0 b-I b+1) z u (show i+2 ≤ (t++l.drop 2).length by omega)
  apply q.trans
  have a : Ends ((t++l.drop 2).drop (i+2)) [f,f] :=
    after (further t v) (by simp only [List.length_cons,List.length_nil];omega)
  exact SingleDualList.finish (x := U s) a (by
    rw [List.length_drop,List.length_cons,List.length_cons,List.length_nil]
    omega : b.N-5+[f,f].length=((t++l.drop 2).drop (i+2)).length)

theorem partialReset (r : Response b x f l) (p : T 1) :
    Conv (app (U s ⬝ p) l) (state s f) := by
  obtain ⟨t,h,g⟩ := atOrigin r p
  by_cases m : b.n=2
  · exact g.trans (twice r h m)
  exact g.trans (normal r h m)

end FrontierResearch.SingleZeroReset

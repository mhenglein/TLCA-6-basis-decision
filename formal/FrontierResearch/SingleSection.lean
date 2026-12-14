import FrontierResearch.SingleShelter

/-! Each section starts by applying its chosen coefficient to the preceding result. Further steps apply that coefficient, or append any nonempty tree of it. The final step appends such a tree. -/
namespace FrontierResearch.SingleSection
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleShape (Block dot)
open SingleWord (render tree)
open SingleShelter (Inside)
open SingleReturn (To Returns)
open SingleSeen (Seen Shows)

inductive Part
  | start
  | L (p : Part)
  | D (p : Part) (d : Block)

def fold (app : α → α → α) (a x : α) : Part → α
  | .start => app a x
  | .L w => app a (fold app a x w)
  | .D w d => app (fold app a x w) (render app a d)

def span (a x : Raw) := fold Raw.ap a x

theorem readTree (a b x : Raw) (y : Row) (d : Block) :
    run a b x (render Body.fork y d) = tree (run a b x y) d := by
  unfold tree
  induction d with
  | leaf => rfl
  | fork _ _ ih iv => rw [render,run,render,ih,iv]

theorem read (a b x : Raw) (y z : Row) (w : Part) :
    run a b x (fold Body.fork y z w) = span (run a b x y) (run a b x z) w := by
  unfold span
  induction w with
  | start => rfl
  | L _ ih => rw [fold,run,fold,ih]
  | D _ d ih => rw [fold,run,fold,ih,readTree]; rfl

theorem paired (g : Inside a z p q) (d : Block) : Inside a z (tree p d) (tree q d) := by
  induction d with
  | leaf => exact g
  | fork _ _ ih iv => exact .ap ih iv

theorem inside (w : Part) (a z : Raw) : Inside a z (span a X w) (span a z w) := by
  induction w with
  | start => exact .ap .same .input
  | L _ ih => exact .ap .same ih
  | D _ d ih => exact .ap ih (paired .same d)

theorem stored (h : old a) (v : Store p (a ⋄ x)) (w : Part) : Store p (span a x w) := by
  induction w with
  | start => exact v
  | L _ ih => exact .ap (.plain h) ih
  | D _ d ih => exact .ap ih (.plain (SingleWord.plain h d))

theorem through (h : Returns c a) (w : Part) (x : Raw) : To c (span a x w) x := by
  induction w with
  | start => exact h _
  | L _ ih => exact SingleReturn.after (h _) ih
  | D _ _ ih => exact SingleReturn.arg ih _

theorem take (e : Shows c q n) (v : Store p q) : Shows c p n := by
  obtain ⟨l,i,o,b,w⟩ := e
  exact SingleSeen.widen (SingleSeen.extract w (apply_old v o)) b

theorem placed (a x : Raw) (g : old a) (w : Part) :
    SingleFreeze.put x (span a X w) = span a x w := by
  unfold span
  induction w with
  | start => rw [fold,SingleFreeze.put,SingleFreeze.plain _ g];rfl
  | L _ ih => rw [fold,SingleFreeze.put,SingleFreeze.plain _ g,ih];rfl
  | D _ d ih =>
    change SingleFreeze.put x (fold Raw.ap a X _ ⋄ tree a d) = _
    rw [SingleFreeze.put,SingleFreeze.plain _ (SingleWord.plain g _),ih]; rfl

theorem frozen (e : Shows c (SingleFreeze.put x p) n) : Shows c p n := by
  obtain ⟨l,i,o,b,w⟩ := e
  rw [← SingleFreeze.stackEq x _ o] at w
  obtain ⟨j,d,r⟩ := SingleFreeze.freeze w
  exact ⟨l,j,o,Nat.le_trans d b,r⟩

theorem land (s : SingleResolve.Frame) (h : SingleShelter.Two s) (q : Path s.c a .u)
    (v : Shows s.c (span a X w ⋄ tree a d) n) (z : Raw) :
    To s.c (span a z w ⋄ tree a d) z := by
  obtain ⟨l,_,_,_,e⟩ := v
  have g : Inside a z (tree a d) (tree a d) := paired .same d
  cases w with
  | start => exact SingleShelter.travel s h q .same .input g e
  | L w => exact SingleShelter.travel s h q .same (inside w a z) g e
  | D w b => exact SingleShelter.travel s h q (inside w a z) (paired .same b) g e

theorem sectionStep (s : SingleResolve.Frame) (h : SingleShelter.Two s)
    (v : Shows s.c (span a x w ⋄ tree a d) n) (o : old a) (k : SingleResolve.Shorter s.c n) :
    SingleReturn.Kind s.c a ∧ ∀ z, To s.c (span a z w ⋄ tree a d) z := by
  have e : Shows s.c (span a X w ⋄ tree a d) n := by
    apply frozen (x := x)
    rw [SingleFreeze.put,placed _ _ o,SingleFreeze.plain _ (SingleWord.plain o _)]
    exact v
  have j := k a o (take e (.ap (stored o .source _) (.plain (SingleWord.plain o d))))
  refine ⟨j,fun z => ?_⟩
  rcases j with u|u
  · exact SingleReturn.arg (through u _ _) _
  · exact land s h u e z

end FrontierResearch.SingleSection

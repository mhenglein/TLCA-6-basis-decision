import FrontierResearch.SingleLinked1215SoftPrefix

/-! The terminal occurrence sends both incoming walks to the
bottom or to the triple of a unary operator on that bottom. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


theorem feedStep2 (u : Feed2 p e n) (step : Step rule p q) : Feed2 q e n :=
  feedSoft2 u (.step step (softRefl _))

theorem noFedUnary (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (lt : n<N) (u : Feed2 (R v) e n) (a : On rule (R v) e m)
    (path : Path rule v (.k ⋄ t) ∨ Path rule v (.u ⋄ t))
    (live : Live rule t) (dead : ¬Live rule (R t)) : False := by
  rcases path with d|d
  · have g := pathStem (z:=Q v) d
    obtain ⟨_,_,act⟩ := softAct (softPack g) a (softId _)
    exact dead (feedLive (feedOne (feedSoft2 u (softPack g))) act)
  obtain ⟨_,_,_,_,_,_,_,_,le,h,_⟩ := feedDoubles no free lt u a
  exact noPreparedZeros no free quiet (by omega) h.first h.second h.left h.right h.act
    live (prepareR (pack d))

theorem softEnd {o l' : List Raw} (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (le : n+(i+j+k)<N) (u : Pass rule p (R v) (l++w::e) o i)
    (h : Walk rule a b v tri thd o s j) (eq : (l++w::e).length=s.length)
    (g : Band t r v l' s k) (rel : SameTail l l') (d : On rule t r m)
    (cycle : Kite w) (dead : ¬Live rule (R t))
    (src : Feed2 (stack (p ⋄ R v) l ⋄ w) e n) : False := by
  obtain ⟨_,un,_⟩ := bandUnary g
  have active := bandOn g d
  have high := (upper no (by omega) u (along h active)).1
  have low := walkUpper no (by omega) h active
  have ne : o.length≠s.length := fun a => unaryNoWalk ⟨_,_,h,a⟩ active un
  obtain ⟨rfl,rfl⟩ := tripleLeft un h (by omega)
  have top := (peaks no free).1 (by omega) u (.left active) (by omega)
  cases g with
  | one v c =>
    cases rel
    have f := softPress no free (by omega) top (.left active) cycle
    exact noFedUnary no free quiet (by omega) (deliver2 f src) (.left active)
      c ⟨_,_,d⟩ dead
  | add cert _ g =>
    cases rel
    have fst := offLeft no free (by omega) top cert g d
    have f := softPress no free (by omega) fst d cycle
    exact dead (feedLive (feedOne (deliver2 f src)) d)

theorem softTerminal {l' : List Raw} (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (le : n+(i+k)<N) (u : TakesEnd v (l++w::e) s p i) (eq : (l++w::e).length=s.length)
    (g : Band t r v l' s k) (rel : SameTail l l') (d : On rule t r m)
    (cycle : Kite w) (dead : ¬Live rule (R t))
    (src : Feed2 (stack (p ⋄ v) l ⋄ w) e n) : False := by
  induction u with
  | step d' _ ih =>
    have step := Step.left (stack_step (.left d' (r:=v)) l) (r:=w)
    exact ih (by omega) (feedStep2 src step)
  | @endBlock c q _ _ _ f y =>
    have step := Step.left (stack_step (fire (a:=c) (b:=q) (t:=v)) l) (r:=w)
    exact softEnd no free quiet (by omega) f y eq g rel d cycle dead (feedStep2 src step)

end FrontierResearch.SingleLinked1215

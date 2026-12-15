import FrontierResearch.SingleLinked1215SoftTerminal

/-! Bare U with one, two or three or more layers. For two layers the
primitive models give the same remaining list in both cases. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- If the model is U, then w itself must pass. In this phase its
pass consumes precisely the first operand, with the tail unchanged. -/
theorem peelModel (h : Kite w) (g : Model v y (w::s) r j) :
    s=r ∧ Soft (v ⋄ w) y := by
  obtain ⟨_,_,op,d,_,u⟩ := g
  rcases op with rfl|rfl
  · exact ⟨passesK u,softPack (pathStem d)⟩
  cases casesPass u with
  | step st => cases st
  | u f =>
    have form := kitePass h f
    obtain ⟨_,eq⟩ := formPeel form f
    cases eq
    exact ⟨rfl,softPath (SingleSuffix.left d _) (.drop form (softRefl _))⟩

def SoftInduction (t : Raw) (k N b : Nat) :=
  ∀ {p v w : Raw} {l e s r : List Raw} {i j m n : Nat}, i+j<b → n+(i+j)+k<N →
    Pass rule p v (l++w::e) s i → (l++w::e).length=s.length →
    Band t r v l s j → On rule t r m → Kite w → NoMeet t r k N →
    Feed2 (stack (p ⋄ v) l ⋄ w) e n → False

theorem softAtTwo {o : List Raw} {c : Nat} (le : n+(i+j+c)+k<N)
    (next : SoftInduction t k N (i+j+c))
    (u : Pass rule .u v (R y::w::e) s i) (eq : (R y::w::e).length=s.length)
    (model : Model v y s o j) (g : Band t r y [] o c)
    (d : On rule t r m) (cycle : Kite w) (stop : NoMeet t r k N)
    (src : Feed2 (.u ⋄ v ⋄ R y ⋄ w) e n) : False := by
  obtain ⟨_,_,rfl,rfl,f,len⟩ := bareNeutral u eq
  obtain ⟨rfl,prep⟩ := peelModel cycle model
  have start := feedSoft2 (feedStep2 src fire)
    (.pair (.pair (softRefl _) prep) (softRefl _))
  obtain ⟨_,_,f',os,lo⟩ := softPass f (softRefl _) prep (softId _)
  cases g with
  | one head path =>
    obtain ⟨_,_,head',rs,lo'⟩ := softPeak head os
    obtain ⟨_,_,act⟩ := softAct (softRefl _) d rs
    exact next (l:=[]) (by omega) (by omega) f' (len.trans (softLen os))
      (.one head' path) act (kiteR cycle) (noMeetNext stop rs) start

theorem softAtThree {o b' : List Raw} {a' : Nat}
    (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N) (le : n+(i+j+(k+a'))<N)
    (u : Pass rule .u v (R y::R x::(l++w::e)) s i)
    (eq : (R y::R x::(l++w::e)).length=s.length)
    (v' : Peak y v s o j) (model : Model v y s o j)
    (head : Peak x y o b' k) (outer : Model y x o b' k)
    (g : Band t r x l b' a') (d : On rule t r m)
    (cycle : Kite w) (dead : ¬Live rule (R t))
    (src : Feed2 (stack (.u ⋄ v ⋄ R y ⋄ R x) l ⋄ w) e n) : False := by
  obtain ⟨_,_,rfl,rfl,f,len⟩ := bareNeutral u eq
  obtain ⟨_,_,op,path,c,h⟩ := model
  rcases op with rfl|rfl
  · cases passesK h
    have lower := preBand no free (by omega) v' (pathStem path) (.add head outer g) d
    obtain ⟨_,un,_⟩ := bandUnary g
    have term := stackedEnd no (by omega) (modelHead outer) un f len (bandOn lower d)
    have st := Step.left (stack_step (fire (a:=v) (b:=R y) (t:=R x)) l) (r:=w)
    exact softTerminal no free quiet (l:=R (R x)::l) (by omega) term len lower .cons d
      cycle dead (feedStep2 src st)
  have hi := peakGain v'
  rw [List.length_cons] at hi
  exact noModelU no free (by omega) h (by omega) head g d

theorem softBare (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (le : n+(i+j)+k<N) (next : SoftInduction t k N (i+j))
    (u : Pass rule .u v (l++w::e) s i) (eq : (l++w::e).length=s.length)
    (g : Band t r v l s j) (d : On rule t r m)
    (cycle : Kite w) (dead : ¬Live rule (R t)) (stop : NoMeet t r k N)
    (src : Feed2 (stack (.u ⋄ v) l ⋄ w) e n) : False := by
  cases g with
  | one h =>
    exact noFeedGuard no free (by omega) src (.left (.right u (summit h d)))
      (.left (peakGuard h))
  | add v' model upper =>
    rw [← Nat.add_assoc] at le next
    cases upper with
    | one h d' =>
      exact softAtTwo (by omega) next u eq model (.one h d') d cycle stop src
    | add head m' g =>
      exact softAtThree no free quiet (by omega) u eq v' model head m' g d cycle dead src

end FrontierResearch.SingleLinked1215

import FrontierResearch.SingleLinked1215Band

/-! The primitive U at a neutral receiver, with the supplied triples kept in order. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleArity renaming trans → chase

theorem foldFence (u : Fold x p e s i) (h : Fence t x k) : Fence t p k := by
  induction u with
  | here => exact h
  | step d _ ih => exact .pre d (ih h)
  | lift _ _ ih => exact ih (fenceR h)
  | join _ _ l r => exact l (r h)

theorem pathStem (f : Path rule v (.k ⋄ y)) :
    Path rule (v ⋄ z) y := chase (SingleSuffix.left f _) (.more .k .done)

theorem preBand (no : ¬Earn N) (free : ¬Encounter N) (le : i+j≤N)
    (v' : Peak y v (z::s) s i) (path : Path rule (v ⋄ z) y)
    (g : Band t r y l s j) (a : On rule t r m) :
    Band t r (v ⋄ z) l s (i+j) := by
  cases g with
  | one f c =>
    exact .one ((peaks no free).2 (by omega) v' f a)
      (c.imp (chase path) (chase path))
  | add p model b =>
    obtain ⟨_,_,op,d,le',u⟩ := model
    rw [← Nat.add_assoc]
    exact .add ((peaks no free).2 (by omega) v' p (bandOn b a))
      ⟨_,_,op,chase path d,by omega,u⟩ b

theorem bareNeutral (f : Pass rule .u v (y::z::e) s i) (eq : (y::z::e).length=s.length) :
    ∃ l n, i=n+1 ∧ s=z::l ∧ Pass rule y (v ⋄ z) (R z::e) l n ∧
      (R z::e).length=l.length := by
  cases casesPass f with
  | step d => cases d
  | u g => exact ⟨_,_,rfl,rfl,g,by simp only [List.length_cons] at eq ⊢;omega⟩

theorem noModelU {qList : List Raw} (no : ¬Earn N) (free : ¬Encounter N) (le : i+j+k<N)
    (pass : Pass rule .u y (R x::s) e i) (len : e.length=s.length)
    (head : Peak x y e l j) (lower : Band t r x qList l k) (a : On rule t r m) :
    False := by
  obtain ⟨_,un,live⟩ := bandUnary lower
  obtain ⟨_,_,_,_,cost,h,d⟩ := bandPeak lower a
  exact noUpperU no free (by omega) pass len head h d (notPlainR un (live a))

def BandInduction (t : Raw) (N : Nat) :=
  ∀ {p v w : Raw} {l e s r : List Raw} {i j m : Nat}, i+j<N →
    Pass rule p v (l++w::e) s i → (l++w::e).length=s.length →
    Band t r v l s j → On rule t r m → Wall t w →
    ¬Fence t (stack (p ⋄ v) l ⋄ w) 0 → After rule (R t) (stack (p ⋄ v) l ⋄ w) →
    Landing t (stack (p ⋄ v) l ⋄ w) e r (i+j) m

theorem atTwo {o : List Raw} (no : ¬Earn N) (free : ¬Encounter N) (le : i+j+k≤N)
    (next : BandInduction t (i+j+k))
    (u : Pass rule .u v (R y::w::e) s i) (eq : (R y::w::e).length=s.length)
    (v' : Peak y v s o j) (model : Model v y s o j) (g : Band t r y [] o k)
    (d : On rule t r m) (wall : Wall t w)
    (clear : ¬Fence t (.u ⋄ v ⋄ R y ⋄ w) 0) :
    After rule (R t) (.u ⋄ v ⋄ R y ⋄ w) → Landing t (.u ⋄ v ⋄ R y ⋄ w) e r (i+j+k) m := by
  intro fast
  obtain ⟨_,_,rfl,rfl,f,len⟩ := bareNeutral u eq
  obtain ⟨_,_,op,path,c,h⟩ := model
  rcases op with rfl|rfl
  · cases passesK h
    have lower := preBand no free (by omega) v' (pathStem path) g d
    have ans := next (l:=[]) (by omega) f len lower d (Wall.arg wall)
      (fun bad => clear (.pre fire bad)) (quickStep fast fire)
    rw [Nat.add_right_comm _ 1,Nat.add_right_comm _ 1,Nat.add_assoc _ j]
    exact oneLanding fire ans
  have block : Wall t (v ⋄ w) := pathWall (SingleSuffix.left path w) (.u wall)
  have act := Active.left (summit v' (bandOn g d))
  have fence := raiseFence no (by omega) f act (Nat.le_of_eq len.symm) (.base block)
  exact (clear (.pre fire (.ap fence (.up (.base (.arg wall)) (Nat.zero_le _))))).elim


theorem atThree {o b' : List Raw} {a' : Nat}
    (no : ¬Earn N) (free : ¬Encounter N) (le : i+j+(k+a')<N)
    (u : Pass rule .u v (R y::R x::(l++w::e)) s i)
    (eq : (R y::R x::(l++w::e)).length=s.length)
    (v' : Peak y v s o j) (model : Model v y s o j)
    (head : Peak x y o b' k) (outer : Model y x o b' k)
    (g : Band t r x l b' a') (d : On rule t r m) (wall : Wall t w)
    (clear : ¬Fence t (stack (.u ⋄ v ⋄ R y ⋄ R x) l ⋄ w) 0) :
    Landing t (stack (.u ⋄ v ⋄ R y ⋄ R x) l ⋄ w) e r (i+j+(k+a')) m := by
  obtain ⟨_,_,rfl,rfl,f,len⟩ := bareNeutral u eq
  obtain ⟨_,_,op,path,c,h⟩ := model
  rcases op with rfl|rfl
  · cases passesK h
    have lower := preBand no free (by omega) v' (pathStem path) (.add head outer g) d
    obtain ⟨_,un,_⟩ := bandUnary g
    have term := stackedEnd no (by omega) (modelHead outer) un f len (bandOn lower d)
    have st := Step.left (stack_step (fire (a:=v) (b:=R y) (t:=R x)) l) (r:=w)
    have land := terminalBand no free (l:=R (R x)::l) (by omega) term len lower .cons d wall
      (fun bad => clear (.pre st (.base bad)))
    rw [Nat.add_right_comm _ 1,Nat.add_right_comm _ 1,Nat.add_assoc _ j]
    exact oneLanding st land
  have hi := peakGain v'
  rw [List.length_cons] at hi
  exact (noModelU no free (by omega) h (by omega) head g d).elim

theorem bareBand (no : ¬Earn N) (free : ¬Encounter N) (le : i+j<N)
    (next : BandInduction t (i+j))
    (u : Pass rule .u v (l++w::e) s i) (eq : (l++w::e).length=s.length)
    (g : Band t r v l s j) (d : On rule t r m)
    (wall : Wall t w) (clear : ¬Fence t (stack (.u ⋄ v) l ⋄ w) 0) :
    After rule (R t) (stack (.u ⋄ v) l ⋄ w) → Landing t (stack (.u ⋄ v) l ⋄ w) e r (i+j) m := by
  intro fast
  cases g with
  | one => exact (clear (.base (.u wall))).elim
  | add v' model upper =>
    rw [← Nat.add_assoc] at le next ⊢
    cases upper with
    | one h d' =>
      exact atTwo no free (by omega) next u eq v' model (.one h d') d wall clear fast
    | add head m' g =>
      exact atThree no free (by omega) u eq v' model head m' g d wall clear

end FrontierResearch.SingleLinked1215

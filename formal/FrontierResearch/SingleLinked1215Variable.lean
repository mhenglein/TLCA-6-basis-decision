import FrontierResearch.SingleLinked1215Applied

/-! The two branches at the final receiver R(y). -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)

/-- Unlike a preparation, this retains the receiver y of the
head reduct of Q(y). The two walks end at the original output. -/
theorem twoVariable (no : ¬Earn N) (free : ¬Encounter N) (lt : i<N)
    (u : Pass rule (Q y) w e s i) (hi : e.length=s.length+1)
    (act : On rule w s m) (head : Path rule y (.u ⋄ x)) (live : Live rule x)
    (miss : ∀ {l r j k}, j+k<i → EvenWalk (R w) r l j → EvenWalk w l s k → False) :
    False := by
  obtain ⟨_,bound,f₀⟩ := SingleTwinLoop.drop (SingleSuffix.left head _) u
  cases casesPass f₀ with
  | step d => exact stuckU d
  | inner f g =>
    have a := (upper no (by omega) g act).1
    obtain ⟨_,_,v⟩ := SingleTwinLoop.drop head f
    cases casesPass v with
    | step d => exact nu d
    | one => simp only [List.length_cons] at a hi;omega
  | endBlock f g =>
    have a := (upper no (by omega) f (along g act)).1
    have b := walkUpper no (by omega) g act
    obtain ⟨_,le,v⟩ := SingleTwinLoop.drop (SingleSuffix.left head _) f
    apply firstLive no free (by omega) v (by omega) (along g act) live
    intro _ _ cost z
    exact miss (by omega) z ⟨_,_,g,by omega⟩

/-- A single application of the same first slot. Both previous
walks are retained, as is the peak on v. -/
structure Deep (x v : Raw) (s r : List Raw) (k N : Nat) : Prop where
  peak : Peak x v s r k
  data : ∃ e l o b i j d m n, i+(j+d)+n+k<N ∧
    DoubleZero (x ⋄ v) e l o b i j d (n+(k+m)) ∧
    b.length=s.length ∧ Pass rule x v b s n ∧ On rule x r m


theorem deepCross (u : Deep x v s r k N) : Crossing x v N := by
  obtain ⟨_,_,_,_,_,_,_,_,_,lt,d,h,f,a⟩ := u.data
  exact ⟨_,_,_,_,_,_,by omega,
    ⟨.k,.k,.right d.first (.right d.second .here),d.left.trans d.right⟩,
    f,h,_,_,_,_,Nat.le_refl _,u.peak,a⟩

theorem deepNotUniform (no : ¬Earn N) (free : ¬Encounter N)
    (u : Deep x v s r k N) : ¬UniformEnd x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,a⟩ := u.data
  exact fun end' => noCross no free ⟨_,_,a⟩ end' (deepCross u)

/-- An earlier source reaches the exact input of the walk
through R(v). The original activation at the bottom is free. -/
structure OuterLoss (x v : Raw) (s r : List Raw) (k N : Nat) : Prop where
  peak : Peak x v s r k
  clock : After rule (R x) (R v)
  data : ∃ a b l i j m, i+j+k<N ∧ Source (R v) l i ∧
    Walk rule a b v tri thd l s j ∧ s.length=l.length+1 ∧ On rule x r m

theorem divided {d : Nat} (no : ¬Earn N) (free : ¬Encounter N)
    (lt : d+i+k<N) (src : Source (.u ⋄ x ⋄ Q y ⋄ v ⋄ w) e d)
    (fast : After rule (R x) (.u ⋄ x ⋄ Q y ⋄ v ⋄ w))
    (wall : Wall t w) (clear : ¬Wall t (.u ⋄ x ⋄ Q y ⋄ v ⋄ w))
    (head : Path rule y (.u ⋄ x))
    (f : Pass rule (.u ⋄ x ⋄ Q y) v (w::e) s i) (len : (w::e).length=s.length)
    (h : Peak x v s r k) (a : On rule x r m) :
    ¬Deep x v s r k N → OuterLoss x v s r k N := by
  intro shallow
  have act := summit h a
  cases casesPass f with
  | step u => exact (stuckU u).elim
  | @inner _ _ _ _ mid _ _ _ g u =>
    have h₁ := (upper no (by omega) g (.right u act)).1
    rw [List.length_cons] at h₁
    have h₂ := (upper no (by omega) u act).1
    have ne : mid.length≠s.length+1 :=
      fun l => plainDead (plainOnPeak no free (by omega) u l h a) ⟨_,_,a⟩
    apply False.elim
    apply twoVariable no free (by omega) g (by rw [List.length_cons];omega)
      (.right u act) head ⟨_,_,a⟩
    intro _ _ _ _ cost outer inner
    obtain ⟨_,_,_,_,eq,front,b₁,back,b₂⟩ :=
      twoWalks no free (by omega) outer inner (.right u act)
    exact shallow ⟨h,_,_,_,_,_,_,_,_,_,by omega,
      ⟨outer,front,back,b₁,b₂,.right u act⟩,by omega,u,a⟩
  | @endBlock _ _ _ _ mid _ _ _ g u =>
    have h₁ := (upper no (by omega) g (along u act)).1
    have h₂ := walkUpper no (by omega) u act
    have ne : mid.length≠s.length :=
      fun l => free ⟨_,_,_,_,_,_,_,_,by omega,⟨_,_,u,l⟩,h,a⟩
    have top := (peaks no free).1 (by omega) g (along u act) (by omega)
    have cut := (press no free (by omega) top (along u act) wall).resolve_left
      (fun bad => clear (.step (.left fire) bad))
    have step := Fold.step (.left fire) cut
    exact ⟨h,quickFold fast step,_,_,_,_,_,_,by omega,moveSource src step,u,by omega,a⟩


theorem beforeDrop (u : Path rule p q) (f : Pass rule p v (w::e) s n) :
    ∃ i j, i+j=n ∧ Fold (q ⋄ v ⋄ w) (p ⋄ v ⋄ w) e e i ∧ Pass rule q v (w::e) s j := by
  induction u generalizing n with
  | done => exact ⟨_,_,Nat.zero_add _,.here,f⟩
  | more d _ ih =>
    obtain ⟨_,rfl,g⟩ := needed d f
    obtain ⟨_,_,eq,h,k⟩ := ih g
    exact ⟨_,_,by omega,.step (.left (.left d)) h,k⟩

theorem fromVariable (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i+j<N) (sh : Shift t e (t::l) l i k 0) (c : Corner t y v x l j r)
    (head : Path rule y (.u ⋄ x)) (fast : After rule (R x) (Q t)) :
    ∃ s n, ¬Deep x (v ⋄ t) s r n N → OuterLoss x (v ⋄ t) s r n N := by
  obtain ⟨_,_,_,_,_,_,_,_,_,cost,path,u,len,g,_,_,h,a⟩ := c.data
  have peak := (peaks no free).2 (by omega) g h a
  have act := summit peak a
  have on := SingleFollow.push fire (Active.right u act |> Active.left)
  have active := onward path on
  have price := sh.price
  obtain ⟨_,_,_,le,w⟩ := sh.next
  have clear := fun {q} (s : Step rule (Q t) q) (bad : Wall t q) =>
    mayEscape ⟨_,_,active⟩ s (.base bad)
  obtain ⟨f,_⟩ := journeyStrip no free (by omega) clear (fromWalk w) path on
  obtain ⟨_,_,eq,d,pass⟩ := beforeDrop (SingleSuffix.left head _) u
  have chain := Fold.join f (.step fire d)
  have src := moveSource (fromWalk w) chain
  have guard : Clear t (.u ⋄ v ⋄ R y) := journeyClear no (by omega) path (fun st => mayEscape ⟨_,_,active⟩ st) on
  exact ⟨_,_,divided no free (by omega) src (quickFold fast chain)
    (t:=t) (.core (.feed .root)) (fun bad => guard fire (.base (foldWall d bad)))
    head pass len peak a⟩

end FrontierResearch.SingleLinked1215

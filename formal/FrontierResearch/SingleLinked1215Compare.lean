import FrontierResearch.SingleLinked1215Side

/-! Two incompatible duties of b at the step where the maximal
outer passage uses the terminal. The argument changes from a t to a Q(t).
Erasure on the former is unconditional. The latter must be able to pass. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleRightFilter (Guard)

variable {o : List Raw}

inductive LeftChain : Raw → Raw → Raw → Prop
  | root {a b : Raw} : LeftChain (.u ⋄ a ⋄ b) a b
  | step {p q a b : Raw} : Step rule p q → LeftChain q a b → LeftChain p a b
  | inner {v w a b : Raw} : LeftChain v a b → LeftChain (.u ⋄ v ⋄ w) a b

/-- Every stack in the two duties is retained. The second duty may
have a different initial list because the passage has already entered
some inner occurrences. -/
structure Switch (t a b : Raw) (N : Nat) (e s r l o : List Raw) (i j k : Nat) : Prop where
  price : i+j+k<N
  receive : Pass rule b (a ⋄ t) (R t::e) s i
  max : s.length=e.length
  other : Pass rule (b ⋄ (a ⋄ Q t)) (R (Q t)) r l j
  gain : r.length=l.length+1
  follow : EvenWalk (Q t) l o k
  live : ∃ m, On rule (a ⋄ t) s m
  fold : Fold (a ⋄ t) (b ⋄ (a ⋄ t) ⋄ R t) e s i
  erase : ∀ p, Change t (b ⋄ (a ⋄ t)) p → Erases p
  fixed : ¬Change t (a ⋄ t) (a ⋄ Q t)
  clear : ¬Wall t (a ⋄ t)

theorem noConst (v : Switch t a b N e s r l o i j k) : ∀ x, a≠.k ⋄ x := by
  intro x eq
  apply v.fixed
  subst a
  exact .erased (.same _)

theorem switchAt (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i+j+k<N) (clear : ∀ {q}, Step rule (.u ⋄ a ⋄ b ⋄ t) q → ¬Wall t q)
    (u : Pass rule b (a ⋄ t) (R t::e) s i) (h : s.length=e.length)
    (v : Pass rule (b ⋄ (a ⋄ Q t)) (R (Q t)) r l j) (eq : r.length=l.length+1)
    (w : EvenWalk (Q t) l o k) (act : On rule (a ⋄ t) s m) :
    Switch t a b N e s r l o i j k := by
  have alive : ¬Wall t (b ⋄ (a ⋄ t) ⋄ R t) := fun f => clear fire f
  have peak := (peaks no free).1 (by omega) u act (by rw [List.length_cons,h])
  have wall : Wall t (R t) := .core (.feed .root)
  have fold := (press no free (by omega) peak act wall).resolve_left alive
  have anyP : ∀ p, Change t (b ⋄ (a ⋄ t)) p → Erases p :=
    fun _ g => eraseWall no free (by omega) peak act wall alive g
  exact ⟨lt,u,h,v,eq,w,⟨_,act⟩,fold,anyP,fun y => anyP _ (.pair (.same _) y) v,
    fun bad => alive (foldWall fold bad)⟩

theorem clearInside (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i<N) (clear : ∀ {q}, Step rule (.u ⋄ a ⋄ b ⋄ t) q → ¬Wall t q)
    (u : Pass rule b (a ⋄ t) (R t::e) s i) (h : s.length=e.length)
    (act : On rule (a ⋄ t) s m) : ¬ Wall t (a ⋄ t) := by
  have peak := (peaks no free).1 (Nat.lt_succ_of_lt lt) u act (by rw [List.length_cons,h])
  have wall : Wall t (R t) := .core (.feed .root)
  rcases press no free (by omega) peak act wall with blocked|fold
  · exact (clear fire blocked).elim
  exact fun bad => clear fire (foldWall fold bad)


def Separate (t p : Raw) (N : Nat) (o : List Raw) :=
  ∃ a b e s r l i j k n, LeftChain p a b ∧
    Switch t a b N e s r l o i j k ∧ Side t a s n

theorem compareSide (no : ¬Earn N) (free : ¬Encounter N)
    (lt : n+k≤N) (clear : ∀ {q}, Step rule (p ⋄ t) q → ¬Wall t q)
    (side : Side t p e n) (pass : Pass rule p (Q t) r o k)
    (act : On rule (Q t) o m) (gain : r.length=o.length+1) :
    Separate t p N o := by
  induction k using Nat.strongRecOn generalizing n p e r with
  | ind k ih =>
    cases casesPass pass with
    | step d u =>
      obtain ⟨_,l,c⟩ := sideStep side d
      obtain ⟨_,_,_,_,_,_,_,_,_,_,h,x⟩ := ih _ (by omega) (by omega)
        (fun d' w => clear (.left d) (.step d' w)) c u gain
      exact ⟨_,_,_,_,_,_,_,_,_,_,.step d h,x⟩
    | k | u => cases sideGuard side with | step d => cases d
    | one => apply False.elim; simp only [List.length_cons] at gain;omega
    | inner f g =>
      have h := (upper no (by omega) f (.right g act)).1
      rw [List.length_cons] at h
      have h' := (upper no (by omega) g act).1
      obtain ⟨_,_,_,cost,v,len,child⟩ := sidePair no free (by omega) side
      obtain ⟨_,on⟩ := sideOn child
      have un := clearInside no free (by omega) clear v len on
      obtain ⟨_,_,_,_,_,_,_,_,_,_,h,x⟩ :=
        ih _ (by omega) (by omega) (fun d w => un (.step d w)) child g (by omega)
      exact ⟨_,_,_,_,_,_,_,_,_,_,.inner h,x⟩
    | endBlock f w =>
      have h := (upper no (by omega) f (along w act)).1
      have h' := walkUpper no (by omega) w act
      obtain ⟨_,_,_,cost,v,len,child⟩ := sidePair no free (by omega) side
      obtain ⟨_,on⟩ := sideOn child
      have x := switchAt no free (by omega) clear v len f (by omega) ⟨_,_,w,by omega⟩ on
      exact ⟨_,_,_,_,_,_,_,_,_,_,.root,x,child⟩


theorem priceQ (h : Junction t x e s r l i j m k n) : Separate t t (i+j) l := by
  have u := sideOf h
  have := h.move.price
  have a := exitActive h.move.exit (summit h.peak h.act)
  have fresh : ¬Sealed t := (neutralHead h.walk (summit h.peak h.act)).2
  exact compareSide h.ordinary h.earlier (by omega)
    (fun d w => fresh ⟨_,d,w⟩) u h.move.pass a h.move.gain

end FrontierResearch.SingleLinked1215

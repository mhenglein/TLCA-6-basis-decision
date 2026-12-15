import FrontierResearch.SingleLinked1215Exit

/-! A special contact still erases a blocked operand uniformly. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}
variable {B : Raw} {D : List Raw}


variable {p' : Raw}

/-- The erasure test extends to the exceptional shapes. A blocked
first operand is required. The resulting expression must escape
the grade-zero test, including the extra application rule. -/
theorem erasePulse (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Extra N)
    (le : i≤N) (u : Pulse B D p (z::e) i) (h : Wall t z)
    (clear : ¬Fence t (p ⋄ z) 0) (v : Change t p p') : Erases p' := by
  induction i using Nat.strongRecOn generalizing p p' z e B D with
  | ind i ih =>
    cases u with
    | regular x =>
      obtain ⟨_,_,_,_,cost,g,a⟩ := x
      exact eraseWall no free (by omega) g a h (fun bad => clear (.base bad)) v
    | step d g =>
      rcases changeStep d v with bad|⟨_,d',w⟩
      · exact (clear (.base (.arg bad))).elim
      intro _ _ _ _ pass
      obtain ⟨_,_,f⟩ := needed d' pass
      exact ih _ (by omega) (by omega) g h (fun y => clear (.pre (.left d) y)) w f
    | @inner a b _ _ mid _ _ g len w =>
      rcases atU2 v with bad|⟨d',c',rfl,k,l⟩
      · exact (clear (.base (.arg bad))).elim
      obtain ⟨_,act⟩ := pulseAct w
      have pb := (peaks no free).1 (by omega) g (.left act)
        (by rw [List.length_cons,len])
      have un : ¬Fence t (b ⋄ (a ⋄ z) ⋄ R z) 0 := fun y => clear (.pre fire y)
      have top := (press no free (by omega) pb (.left act) (.arg h)).resolve_left
        (fun bad => un (.base bad))
      have dx : Erases d' :=
        fun g => ih _ (by omega) (by omega) w h (fun v => un (foldFence top v)) k g
      intro x e r n pass
      cases casesPass pass with
      | step d => exact stuckU d
      | inner _ y => exact dx y
      | endBlock f _ =>
        exact eraseWall no free (by omega) pb (.left act) (.arg h)
          (fun bad => un (.base bad)) (.pair l (.pair k (.wall h))) f
    | special x =>
      cases x with
      | bare => exact (clear (.base (.u h))).elim
      | @one p y _ _ _ _ _ f len b a =>
        rcases atU2 v with bad|⟨d',c',rfl,first,last⟩
        · exact (clear (.base (.arg bad))).elim
        obtain ⟨_,_,rfl,rfl,recv,eq⟩ := bareNeutral f len
        have act := bandOn b a
        have safe : ¬Fence t (R y ⋄ (p ⋄ z) ⋄ R z) 0 := fun bad => clear (.pre fire bad)
        have good : ¬Wall t (p ⋄ z) := by
          intro bad
          have y' := raiseFence no (by omega) recv (.left act) (Nat.le_of_eq eq.symm)
            (.base bad)
          exact safe (.ap y' (.up (.base (.arg h)) (Nat.zero_le _)))
        cases b with
        | add cert model lower =>
          have top : Erases d' := fun pass =>
            eraseWall no free (by omega) cert (bandOn lower a) h good first pass
          obtain ⟨_,_,op,path,_,prim⟩ := model
          rcases op with rfl|rfl
          · cases passesK prim
            have small := preBand no free (by omega) cert (pathStem path) lower a
            have pulse := pulseNeutral no free quiet (l:=[]) (by omega) recv eq small a
            intro x e r n pass
            cases casesPass pass with
            | step d => exact stuckU d
            | inner _ g => exact top g
            | endBlock w _ =>
              exact ih _ (by omega) (by omega) pulse (.arg h) safe
                (.pair last (.pair first (.wall h))) w
          exact (good (pathWall (SingleSuffix.left path z) (.u h))).elim


theorem journeyUnder (v : Journey t q r p e i) (h : Under x q) : Under x p := by
  induction v with
  | done => exact h
  | step d _ ih => exact .step d ih
  | inner _ _ _ ih => exact .inner ih

/-- If the last first slot discards its operand, no earlier receiver
can change to use a terminal on the second computation. -/
theorem retainConstant (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j≤N) (v : Journey t q r p e i) (last : Under (.k ⋄ x) q)
    (clear : Clear t p) (act : On rule (q ⋄ t) r m)
    (f : Pass rule p (Q t) s l j) (hi : s.length=l.length+1)
    (a : On rule (Q t) l k) :
    ∃ o n, n≤j ∧ Pass rule q (Q t) o l n ∧ o.length=l.length+1 := by
  induction v generalizing s j with
  | done => exact ⟨_,_,by omega,f,hi⟩
  | step d _ ih =>
    obtain ⟨_,rfl,u⟩ := needed d f
    obtain ⟨_,_,_,h,g⟩ := ih (by omega) (clearNext clear d) u hi
    exact ⟨_,_,by omega,h,g⟩
  | @inner c b e' mid i j' u eq v ih =>
    have on := onward v act
    have open' := noInnerWall no (by omega) clear u on (by omega)
    cases casesPass f with
    | step d => exact (stuckU d).elim
    | inner y z =>
      have l := (upper no (by omega) y (.right z a)).1
      rw [List.length_cons] at l
      have := (upper no (by omega) z a).1
      obtain ⟨_,_,_,h,g⟩ := ih (by omega) (fun d w => open' (.pre d w)) z (by omega)
      exact ⟨_,_,by omega,h,g⟩
    | endBlock g _ =>
      have top := (peaks no free).1 (by omega) u on (by rw [List.length_cons,eq])
      exact (eraseWall no free (by omega) top on (Wall.core (.feed .root))
        (fun bad => clear fire (.base bad))
        (.pair (.same b) (constantChain (journeyUnder v last))) g).elim

theorem noBareConstant {o b' : List Raw} {a' : Nat}
    (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Extra N)
    (le : i+j+k≤N)
    (u : Pass rule .u v (R y::t::e) s i) (eq : (R y::t::e).length=s.length)
    (v' : Peak y v s o j) (path : Path rule v (.k ⋄ y))
    (prim : Pass rule .k y s o a') (g : Band x r y [] o k) (d : On rule x r m)
    (clear : Clear t (.u ⋄ v ⋄ R y))
    (f : Pass rule (.u ⋄ v ⋄ R y) (Q t) l b' n) : False := by
  obtain ⟨_,_,rfl,rfl,recv,len⟩ := bareNeutral u eq
  cases passesK prim
  have lower := preBand no free (by omega) v' (pathStem path) g d
  have pulse := pulseNeutral no free quiet (l:=[]) (by omega) recv len lower d
  cases casesPass f with
  | step h => exact stuckU h
  | inner _ v => exact excludes ⟨_,path⟩ v
  | endBlock h _ =>
    exact erasePulse no free quiet (by omega) pulse (Wall.core (.feed .root)) (clear fire)
      (.pair (.same _) (constantChain (underPath path))) h

end FrontierResearch.SingleLinked1215

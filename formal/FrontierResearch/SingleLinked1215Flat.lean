import FrontierResearch.SingleLinked1215Unary

/-! At the unique point of divergence, either the receiver is a
uniform eraser on the first input, or the defect is at the receiver
and the first input exposes a unary head. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

variable {o e' : List Raw}

theorem receiverDead (no : ¬Earn N) (free : ¬Encounter N)
    (lt : i+j<N)
    (v : Pass rule b (a ⋄ x) (R x::e) s i) (u : Pass rule a x s r j)
    (act : On rule x r m) (hi : e.length=r.length+1) : ¬ Live rule b := by
  have h := (upper no (by omega) v (.right u act)).1
  have k := (upper no (by omega) u act).1
  rw [List.length_cons] at h
  have peak := (peaks no free).1 (by omega) u act (by omega)
  intro l
  apply level no free v (by omega) l (by rw [List.length_cons];omega) (.right u act)
  rintro ⟨_,_,_,p,g⟩
  exact free ⟨_,_,_,_,_,_,_,_,by omega,g,peak,act⟩

theorem livePair (v : Live rule (.u ⋄ a ⋄ b)) : Live rule a ∨ Live rule b := by
  obtain ⟨_,_,g⟩ := v
  rcases parts g with h|⟨_,_,_,_,_,w⟩
  · rcases parts h with f|⟨_,_,_,_,_,z⟩
    · cases f
    exact .inl ⟨_,_,z⟩
  exact .inr ⟨_,_,w⟩

/-- The first side receives a t with R(t) pushed. The same receiver
on a Q(t) must pass the triple of the square. -/
structure Defect (t a b : Raw) (N : Nat) (e s r l o : List Raw) (i j k : Nat) : Prop where
  price : i+j+k<N
  live : Live rule b
  dead : ¬Live rule a
  receive : Pass rule b (a ⋄ t) (R t::e) s i
  flat : s.length=e.length+1
  other : Pass rule (b ⋄ (a ⋄ Q t)) (R (Q t)) r l j
  gain : r.length=l.length+1
  follow : EvenWalk (Q t) l o k
  shape : Unary a t
  fast : Later rule (R t) (a ⋄ t)
  openHead : ¬Fence t (a ⋄ t) 0
  finish : ∃ r' n m, n<N ∧ Pass rule a t s r' n ∧ s.length=r'.length+1 ∧ On rule t r' m

def Difference (t p : Raw) (N : Nat) (o : List Raw) :=
  ∃ a b e s r l i j k, LeftChain p a b ∧
    ((Switch t a b N e s r l o i j k ∧
        ∃ r' n m, n<N ∧ Pass rule a t s r' n ∧ s.length=r'.length ∧ On rule t r' m) ∨
      Defect t a b N e s r l o i j k)

theorem atTerminal (no : ¬ Earn N) (free : ¬ Encounter N)
    (c : ahead (.u ⋄ a ⋄ b) t) (z : Live rule (R t))
    (h : Clear t (.u ⋄ a ⋄ b)) (v : Live rule (.u ⋄ a ⋄ b))
    (u : Pass rule b (a ⋄ t) (R t::e) s i)
    (exit : Pass rule a t s e' n) (eq : e.length=e'.length) (act : On rule t e' m)
    (pass : Pass rule (b ⋄ (a ⋄ Q t)) (R (Q t)) r l j)
    (gain : r.length=l.length+1) (w : EvenWalk (Q t) l o k)
    (lt : i+n+j+k<N) :
    Difference t (.u ⋄ a ⋄ b) N o := by
  have f := upper no (by omega) u (.right exit act)
  have rb := f.1
  have lb := (upper no (by omega) exit act).1
  rw [List.length_cons] at rb
  have aa : After rule _ _ := (f.2 (by rw [List.length_cons];omega)).1
  have delay : Later rule (R t) (a ⋄ t) := below c aa
  have fast : ahead a t := weaken delay
  have clear := noInnerWall no (by omega) h u (.right exit act) (by omega)
  refine ⟨a,b,e,s,r,l,i,j,k,.root,?_⟩
  by_cases same : s.length=e.length
  · have comp := switchAt no free (by omega)
      (fun d y => h d (.base y)) u same pass gain w (.right exit act)
    -- The first operand need not be live here if the receiver is live.
    exact .inl ⟨comp,_,_,_,by omega,exit,by omega,act⟩
  have dead := maxDead no free (by omega) exit act (by omega) fast z
  have live := (livePair v).resolve_left dead
  have head := unary no free (by omega) exit act (by omega) fast z
    (fun d y => clear (.pre d y))
  exact .inr ⟨by omega,live,dead,u,by omega,pass,gain,w,head,delay,clear,_,_,_,
    by omega,exit,by omega,act⟩


theorem enterPair (no : ¬Earn N) (le : n≤N)
    (c : ahead (.u ⋄ a ⋄ b) t) (z : Live rule (R t))
    (v : Pass rule (.u ⋄ a ⋄ b) t e r n) (eq : e.length=r.length)
    (act : On rule t r m) :
    ∃ s i j, n=i+j+1 ∧ Pass rule b (a ⋄ t) (R t::e) s i ∧ Pass rule a t s r j ∧
      s.length≤e.length+1 ∧ ahead a t := by
  cases casesPass v with
  | step d => exact (stuckU d).elim
  | inner f g =>
    have l := (upper no (by omega) g act).1
    have h := (upper no (by omega) f (.right g act)).2 (by rw [List.length_cons];omega)
    exact ⟨_,_,_,rfl,f,g,by omega,weaken (below c h.1)⟩
  | endBlock f w =>
    have l := walkUpper no (by omega) w act
    have h := (upper no (by omega) f (along w act)).2 (by omega)
    exact (noLate c z (before fire h.1)).elim

theorem compareFlat (no : ¬ Earn N) (free : ¬ Encounter N)
    (lt : i+j≤N) (c : ahead p t) (z : Live rule (R t)) (h : Clear t p) (v : Live rule p)
    (outer : Pass rule p (Q t) e o i) (gain : e.length=o.length+1)
    (onQ : On rule (Q t) o n)
    (inner : Pass rule p t s r j) (eq : s.length=r.length) (act : On rule t r m) :
    Difference t p N o := by
  induction i using Nat.strongRecOn generalizing p s e j with
  | ind i ih =>
    cases casesPass outer with
    | step d w =>
      obtain ⟨_,_,live⟩ := v
      obtain ⟨_,_,a⟩ := take d live
      obtain ⟨_,rfl,f⟩ := needed d inner
      obtain ⟨_,_,_,_,_,_,_,_,_,chain,ans⟩ :=
        ih _ (by omega) (by omega) (hasty c d) (clearNext h d) ⟨_,_,a⟩ w gain f eq
      exact ⟨_,_,_,_,_,_,_,_,_,.step d chain,ans⟩
    | k => exact (noK v).elim
    | u => exact (noU v).elim
    | one => apply False.elim; simp only [List.length_cons] at gain; omega
    | inner f w =>
      have l := (upper no (by omega) f (.right w onQ)).1
      rw [List.length_cons] at l
      have g := (upper no (by omega) w onQ).1
      have dead := receiverDead no free (by omega) f w onQ gain
      have live := (livePair v).resolve_right dead
      obtain ⟨_,_,_,rfl,r₀,u,b,fast⟩ := enterPair no (by omega) c z inner eq act
      have clear := noInnerWall no (by omega) h r₀ (.right u act) b
      have min := (upper no (by omega) r₀ (.right u act)).1
      rw [List.length_cons] at min
      have next : ∀ {p e i}, Pass rule p t e r i → r.length≤e.length →
          e.length≤r.length+1 → ahead p t → Live rule p → i≤N → e.length=r.length := by
        intro p e i u lo len c l le
        exact Nat.le_antisymm (Nat.le_of_not_gt fun b =>
          maxDead no free le u act (by omega) c z l) lo
      obtain ⟨_,_,_,_,_,_,_,_,_,chain,ans⟩ :=
        ih _ (by omega) (by omega) fast (fun d y => clear (.pre d y))
          live w (by omega) u (next u (by omega) (by omega) fast live (by omega))
      exact ⟨_,_,_,_,_,_,_,_,_,.inner chain,ans⟩
    | endBlock f w =>
      have bound := (upper no (by omega) f (along w onQ)).1
      have lo := walkUpper no (by omega) w onQ
      obtain ⟨_,_,_,rfl,r₀,u,_,_⟩ := enterPair no (by omega) c z inner eq act
      exact atTerminal no free c z h v r₀ u eq act f (by omega)
        ⟨_,_,w,by omega⟩ (by omega)

theorem priceFlat (h : Flat t e s r i j m k) : Difference t t (i+j) s := by
  have act := Active.right h.outer (.right h.inner h.act)
  have onQ : On rule (Q t) s (j+m) := .right h.inner h.act
  have clear : Clear t t := fun d => mayEscape ⟨_,_,onQ⟩ d
  exact compareFlat h.least h.earlier (Nat.le_refl _) h.clock ⟨_,_,act⟩ clear
    ⟨_,_,h.act⟩ h.outer h.gainOne onQ h.inner h.equal h.act


theorem fixedK (fixed : Separate (.u ⋄ (.k ⋄ x) ⋄ b) (.u ⋄ (.k ⋄ x) ⋄ b) N o) :
    False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h,v,_⟩ := fixed
  cases h with
  | root => exact noConst v _ rfl
  | step d => exact stuckU d
  | inner h => cases h with | step d => exact stuckK d

theorem noKJunction (h : Junction (.u ⋄ (.k ⋄ y) ⋄ b) x e s r l i j m k n) : False :=
  fixedK (priceQ h)

theorem noBoundary (h : Flat t e s r i j m k) (st : Step rule (Q t) w)
    (path : Path rule w (t ⋄ (.k ⋄ t) ⋄ R (R t) ⋄ R t)) : False := by
  obtain ⟨eq,_,_,_,_,c,u⟩ := boundary h.toFirst st path
  have a : On rule t r m := h.act
  apply level h.least h.earlier u (by omega) ⟨_,_,a⟩
    (by simp only [List.length_cons,eq]) (.right .k a)
  rintro ⟨_,_,_,_,v⟩
  obtain ⟨⟨_,_,p⟩,_⟩ := neutralHead v (.right .k a)
  cases p with | more d => exact stuckK d

def ComparisonTest :=
  (∀ {t x e s r l i j m k n}, Junction t x e s r l i j m k n → ¬Separate t t (i+j) l) ∧
  (∀ {t e s r i j m k}, Flat t e s r i j m k → ¬Difference t t (i+j) s)

theorem noLinked (h : ComparisonTest) (N : Nat) : ¬ Earn N := by
  apply noEvent _ N
  intro t e s r i j m k g _
  exact classified (fun u => h.1 u (priceQ u)) g (fun f => h.2 f (priceFlat f))

theorem byComparison (h : ComparisonTest) :
    ¬ Complete (LastBlock.basis rule) := SingleRightFilter.fourth (noLinked h)

end FrontierResearch.SingleLinked1215

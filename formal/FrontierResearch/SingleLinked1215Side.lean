import FrontierResearch.SingleLinked1215Erase

/-! The other computation when a neutral triple feeds a maximal
certificate. The second duty of the shared receiver is in Compare. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleRightFilter (Guard avoid)

def Tier (p : Raw) (e : List Raw) (n : Nat) :=
  ∃ x r i m, i≤n ∧ Peak x p e r i ∧ On rule x r m

theorem tierOn (v : Tier p e n) : ∃ m, On rule p e m := by
  obtain ⟨_,_,_,_,_,u,a⟩ := v
  exact ⟨_,summit u a⟩

inductive Stem : Raw → Prop
  | k {x : Raw} : Stem (.k ⋄ x)
  | u {x : Raw} : Stem (.u ⋄ x)
  | step {p q : Raw} : Step rule p q → Stem q → Stem p
  | pair {a b : Raw} : Stem a → Stem (.u ⋄ a ⋄ b)

theorem stemGuard (g : Stem p) : Guard p := by
  induction g with
  | k => exact .k
  | u => exact .u
  | step s _ ih => exact .step s ih
  | pair _ ih => exact .left ih

theorem peakStem (u : Peak x p e r n) : Stem p := by
  induction u with
  | k => exact .k
  | u => exact .u
  | step s _ ih => exact .step s ih
  | pair _ _ _ ih => exact .pair ih
  | lift _ _ ih => exact ih

theorem stemStep (g : Stem p) (st : Step rule p q) : Stem q := by
  cases g with
  | k => exact (stuckK st).elim
  | u => exact (nu st).elim
  | pair => exact (stuckU st).elim
  | step d y => cases SingleSuffix.unique d st;exact y

theorem stemPair (g : Stem (.u ⋄ a ⋄ b)) : Stem a := by
  cases g with
  | step d => exact (stuckU d).elim
  | pair g => exact g

theorem tierStep (st : Step rule p q) (u : Tier p e n) : ∃ j, j<n ∧ Tier q e j := by
  obtain ⟨x,r,i,m,b,v,a⟩ := u
  induction v generalizing m with
  | step d y =>
    cases SingleSuffix.unique d st
    exact ⟨_,by omega,_,_,_,_,Nat.le_refl _,y,a⟩
  | k => exact (stuckK st).elim
  | u => exact (nu st).elim
  | pair => exact (stuckU st).elim
  | lift _ w ih =>
    obtain ⟨_,_,g,_⟩ := w
    exact ih st _ (by omega) (along g a)

theorem tierPair (u : Tier (.u ⋄ a ⋄ b) (t::e) n) :
    ∃ s i j, i+j<n ∧ Pass rule b (a ⋄ t) (R t::e) s i ∧ s.length=e.length ∧
      Tier a (t::s) j := by
  obtain ⟨x,r,i,m,h,v,d⟩ := u
  generalize eq : Raw.u ⋄ a ⋄ b=p at v
  generalize eq' : t::e=l at v
  induction v generalizing m with
  | step s => subst_vars; exact (stuckU s).elim
  | k | u => cases eq
  | pair f len g =>
    cases eq
    cases eq'
    exact ⟨_,_,_,by omega,f,len,_,_,_,_,Nat.le_refl _,g,d⟩
  | lift _ w ih =>
    obtain ⟨_,_,g,_⟩ := w
    exact ih _ (by omega) (along g d) eq eq'

inductive Side (t : Raw) : Raw → List Raw → Nat → Prop
  | left {p : Raw} {e : List Raw} {n : Nat} :
      Tier p (t::e) n → Side t p e n
  | right {p : Raw} {e s : List Raw} {i j : Nat} :
      Stem p → ahead p t → Live rule (R t) →
      Pass rule p t e s i → s.length=e.length+1 → Tier t s j → Side t p e (i+j)

theorem sideOn (v : Side t p e n) : ∃ m, On rule (p ⋄ t) e m := by
  cases v with
  | left h =>
    obtain ⟨_,a⟩ := tierOn h
    exact ⟨_,.left a⟩
  | right _ _ _ p _ h =>
    obtain ⟨_,a⟩ := tierOn h
    exact ⟨_,.right p a⟩

theorem sideGuard (v : Side t p e n) : Guard p := by
  cases v with
  | left h =>
    obtain ⟨_,_,_,_,_,g,_⟩ := h
    exact peakGuard g
  | right h => exact stemGuard h

theorem sideStep (v : Side t p e n) (st : Step rule p q) : ∃ k, k<n ∧ Side t q e k := by
  cases v with
  | left h =>
    obtain ⟨_,lt,v⟩ := tierStep st h
    exact ⟨_,lt,.left v⟩
  | right g clk z u eq h =>
    obtain ⟨_,rfl,f⟩ := needed st u
    have c : ahead q t := by
      intro l k a
      obtain ⟨_,_,le,w⟩ := clk a
      obtain ⟨_,rfl,h⟩ := take (.left st) w
      exact ⟨_,_,by omega,h⟩
    exact ⟨_,by omega,.right (stemStep g st) c z f eq h⟩


theorem noEarlyWalk (free : ¬Encounter N) (b : i+j<N)
    (w : EvenWalk t e s i) (v : Tier t s j) : False := by
  obtain ⟨_,_,_,_,le,u,a⟩ := v
  exact free ⟨_,_,_,_,_,_,_,_,by omega,w,u,a⟩

theorem sidePair (no : ¬Earn N) (free : ¬Encounter N) (lt : n<N)
    (v : Side t (.u ⋄ a ⋄ b) e n) :
    ∃ s i j, i+j<n ∧ Pass rule b (a ⋄ t) (R t::e) s i ∧
      s.length=e.length ∧ Side t a s j := by
  cases v with
  | left h =>
    obtain ⟨_,_,_,l,f,eq,g⟩ := tierPair h
    exact ⟨_,_,_,l,f,eq,.left g⟩
  | @right s i j g c live u eq w =>
    obtain ⟨_,act⟩ := tierOn w
    have leaf := stemPair g
    cases casesPass u with
    | step d => exact (stuckU d).elim
    | @inner _ _ _ _ mid _ _ _ f d =>
      have bf := upper no (by omega) f (.right d act)
      have ba := upper no (by omega) d act
      have bnd := bf.1
      rw [List.length_cons] at bnd
      have ad := ba.1
      by_cases big : mid.length = s.length+1
      · obtain ⟨_,_,_,l,h⟩ := locked no (by omega) (stemGuard leaf) d act big
        exact (noEarlyWalk free (by omega) h w).elim
      have slow : After rule _ _ := (bf.2 (by rw [List.length_cons];omega)).1
      have fast : ahead a t := weaken (below c slow)
      by_cases keep : s.length ≤ mid.length
      · obtain ⟨_,sp,k⟩ := (ba.2 keep).2 fast live
        exact (avoid sp (by omega) (stemGuard leaf)).elim
      exact ⟨_,_,_,by omega,f,by omega,.right leaf fast live d (by omega) w⟩
    | @endBlock _ _ _ _ mid _ _ _ f walk =>
      have bf := upper no (by omega) f (along walk act)
      by_cases keep : mid.length ≤ e.length
      · have delay := (bf.2 keep)
        have d : Later rule (.u ⋄ a ⋄ b ⋄ t) (R t) := before fire delay.1
        apply False.elim
        apply no_loop _ live
        intro e n u
        obtain ⟨_,_,le,h⟩ := c u
        obtain ⟨_,_,l,f⟩ := d h
        exact ⟨_,_,by omega,f⟩
      have lb := walkUpper no (by omega) walk act
      exact (noEarlyWalk free (by omega) ⟨_,_,walk,by omega⟩ w).elim


theorem sideOf (h : Junction t x e s r l i j m k n) :
    Side t t l (n+j) := by
  have c : ahead t t := h.move.clock
  have w : Live rule (R t) := by
    obtain ⟨_,_,v,_⟩ := h.walk
    exact ⟨_,_,along v (summit h.peak h.act)⟩
  have g := h.move.exit
  have a : Tier t s j := ⟨_,_,_,_,Nat.le_refl _,h.peak,h.act⟩
  cases g with
  | push => rw [Nat.zero_add];exact .left a
  | loss f l => exact .right (peakStem h.peak) c w f l a

theorem stepsCost (f : Pass rule p x e r i) : 0<i := by
  cases f <;> omega

theorem junctionPair (h : Junction t x e s r l i j m k n) (eq : t=.u ⋄ a ⋄ b) :
    ∃ s' u v, u+v<n+j ∧ Pass rule b (a ⋄ t) (R t::l) s' u ∧
      s'.length=l.length ∧ Side t a s' v := by
  have p := sideOf h
  have := stepsCost h.move.pass
  have := h.move.price
  subst t
  exact sidePair h.ordinary h.earlier (by omega) p

end FrontierResearch.SingleLinked1215

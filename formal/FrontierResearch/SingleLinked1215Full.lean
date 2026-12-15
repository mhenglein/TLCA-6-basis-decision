import FrontierResearch.SingleLinked1215Tower

/-! A cost bound including the activation. This minimum may be realized
by a different term than the minimum of i+j in First. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

/-- Allow all individual gains here. A first positive pair has the
ordinary C085 restrictions by descent on the full cost. -/
def Full (N : Nat) :=
  ∃ (t : Raw) (e s r : List Raw) (i j m : Nat), i+j+m<N ∧
    Pass rule t (Q t) e s i ∧ Pass rule t t s r j ∧ On rule t r m ∧
    r.length<e.length

def FullIH (N : Nat) := ∀ {p x e r i m}, i+m<N →
  Pass rule p x e r i → On rule x r m → Bound p x e r i

theorem fullWalk (no : ¬ Full N) (ih : FullIH N)
    (w : Walk rule a b x tri thd e r n) (h : On rule x r m)
    (lt : n+m<N) : e.length ≤ r.length := by
  cases w with
  | left u =>
    cases u
    exact Nat.le_succ _
  | right f u =>
    have b := (ih (by omega) f (along u h)).1
    cases u with
    | left g => cases g;exact b
    | right v g =>
      cases g
      apply Nat.le_of_not_gt
      exact fun p => no ⟨_,_,_,_,_,_,_,by omega,f,v,h,p⟩

theorem fullBound (no : ¬ Full N) (le : n+m≤N)
    (u : Pass rule p x e r n) (a : On rule x r m) : Bound p x e r n := by
  suffices h : ∀ k, k ≤ N → ∀ {p x e r n m}, n+m=k →
      Pass rule p x e r n → On rule x r m → Bound p x e r n from h _ le rfl u a
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l p x e r n m eq v act
    have h : FullIH k := fun lt => ih _ lt (by omega) rfl
    cases casesPass v with
    | step s g => exact raise s (h (by omega) g act)
    | k => exact baseK
    | u g => exact SingleRightTrack.bareU g (h (by omega) g (.left act))
    | one =>
      simp only [Bound,List.length_cons]
      exact ⟨by omega,fun _ => by exfalso;omega⟩
    | inner f g => exact chain f (h (by omega) f (.right g act)) (h (by omega) g act)
    | endBlock f w =>
      have d : ¬ Full k := by
        rintro ⟨_,_,_,_,_,_,_,lt,rest⟩
        exact no ⟨_,_,_,_,_,_,_,Nat.lt_of_lt_of_le lt l,rest⟩
      exact block (h (by omega) f (along w act)) (fullWalk d h w act (by omega))

structure Fast (t : Raw) (e s r : List Raw) (i j m k : Nat) : Prop where
  least : ¬Full (i+j+m)
  outer : Pass rule t (Q t) e s i
  inner : Pass rule t t s r j
  act : On rule t r m
  gain : r.length < e.length
  outerLo : s.length ≤ e.length
  innerLo : r.length ≤ s.length
  outerHi : e.length ≤ s.length+1
  defect : k+s.length=r.length+1
  clock : ahead t t
  spine : Spine t t s r j k

theorem fastest (no : ¬ Full (i+j+m))
    (u : Pass rule t (Q t) e s i) (v : Pass rule t t s r j)
    (a : On rule t r m) (gain : r.length < e.length) :
    ∃ k, Fast t e s r i j m k := by
  have h := fullBound no (by omega) u (.right v a)
  have f := fullBound no (by omega) v a
  have l := h.1
  have g := f.1
  have z : ahead t t := (h.2 (by omega)).1
  have live' : Live rule (R t) := ⟨_,_,.right u (.right v a)⟩
  obtain ⟨_,w,y⟩ := (f.2 (by omega)).2 z live'
  exact ⟨_,no,u,v,a,gain,by omega,by omega,l,y,z,w⟩

theorem fromFast (test : ∀ {t e s r i j m k}, ¬Fast t e s r i j m k)
    (N : Nat) : ¬ Full N := by
  induction N using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨_,_,_,_,_,_,_,lt,u,v,a,g⟩
    obtain ⟨_,w⟩ := fastest (ih _ lt) u v a g
    exact test w

theorem fullClosed (test : ∀ {t e s r i j m k}, ¬Fast t e s r i j m k) :
    ¬ Complete (LastBlock.basis rule) := by
  apply SingleRightFilter.fourth
  rintro n ⟨_,_,_,_,i,j,m,_,_,u,v,a,g,_⟩
  exact fromFast test _ ⟨_,_,_,_,i,j,m,Nat.lt_succ_self _,u,v,a,g⟩

end FrontierResearch.SingleLinked1215

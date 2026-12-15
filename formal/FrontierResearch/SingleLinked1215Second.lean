import FrontierResearch.SingleLinked1215Balance

/-! A junction forces two more linked zeros at the very end of its first-slot chain. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

/-- Retain both pointwise preparations. The previous stack need not
itself work for the exhibited neutral walks. -/
def Zeros (x : Raw) (r : List Raw) (n m : Nat) :=
  ∃ e l s u w i j k d, i+(j+k)≤n ∧ d≤m ∧ Short rule r u ∧ Short rule u w ∧
    DoubleZero x e l s w i j k d

theorem zerosOf (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j<N)
    (orig : EvenWalk p l e i) (u : LastZero x p e s) (v : Fold x p e s j)
    (act : On rule x s m) : Zeros x s (i+j) m := by
  obtain ⟨_,_,_,_,bound,f,inner,path⟩ := priceLast u act (foldOn v act)
  obtain ⟨_,_,_,len,outer,g⟩ := downstream f orig
  have z := pack path
  obtain ⟨_,_,outer',g',b⟩ := shortEven (prepareR z) outer (sameList _ _)
  obtain ⟨_,_,mid,a,b'⟩ := shortEven (same _ _) inner g
  obtain ⟨_,_,mid',a',b''⟩ := shortEven z mid g'
  obtain ⟨_,l',act'⟩ := shortAct (same _ _) act a
  obtain ⟨_,l'',act''⟩ := shortAct (same _ _) act' a'
  obtain ⟨_,_,_,_,eq,first,left,second,right⟩ :=
    twoWalks no free (by omega) outer' mid' act''
  exact ⟨_,_,_,_,_,_,_,_,_,by omega,by omega,a,a',
    outer',first,second,left,right,act''⟩

theorem zeroUnguarded (no : ¬Earn N) (lt : n≤N) (h : Zeros x s n m) :
    ¬SingleRightFilter.Guard x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,len,_,_,_,v⟩ := h
  have on := Active.right v.second v.act
  have front := (upper no (by omega) v.first on).2 (Nat.le_of_eq v.left.symm)
  obtain ⟨_,spine,eq⟩ := ((upper no (by omega) v.second v.act).2
    (Nat.le_of_eq v.right.symm)).2 front.1 ⟨_,_,.right v.first on⟩
  have := v.right
  exact SingleRightFilter.avoid spine (by omega)

def Tip (t : Raw) (e : List Raw) (k N : Nat) :=
  ∃ d s i j m n, Under (.u ⋄ d) t ∧ Live rule d ∧ ¬SingleRightFilter.Guard d ∧
    Side t (.u ⋄ d) s j ∧ Fold (.u ⋄ d ⋄ t) (Q t) e s i ∧
    LastZero (.u ⋄ d ⋄ t) (Q t) e s ∧ On rule (.u ⋄ d ⋄ t) s m ∧
    n<k ∧ n+i+j<N ∧ Zeros (.u ⋄ d ⋄ t) s (n+i) m

theorem secondJunction (h : Junction t x e s r l i j m k n) : Tip t l k (i+j) := by
  obtain ⟨d,end'⟩ := endU h
  have live := liveEnd end' ⟨_,_,_,_,Nat.le_refl _,h.peak,h.act⟩
  have side := sideOf h
  have b := h.move.price
  have := stepsCost h.move.pass
  obtain ⟨_,_,_,lt,w⟩ := h.move.next
  have fresh := (neutralHead h.walk (summit h.peak h.act)).2
  obtain ⟨_,_,_,cost,y,g,v⟩ := lastSide h.ordinary h.earlier (by omega)
    (fun d bad => fresh ⟨_,d,bad⟩) side (fromWalk w) end'
  rcases v with ⟨a,_⟩|v
  · have act := exitActive h.move.exit (summit h.peak h.act)
    obtain ⟨_,_,_,pass,eq⟩ := keepMax h.ordinary (by omega) h.move.pass act h.move.gain a
    cases casesPass pass with
    | step d => exact (nu d).elim
    | one => apply False.elim;simp only [List.length_cons] at eq;omega
  obtain ⟨_,act⟩ := sideOn y
  have zeros := zerosOf h.ordinary h.earlier (by omega) w v g act
  have openHead := zeroUnguarded h.ordinary (by omega) zeros
  exact ⟨_,_,_,_,_,_,end',live,fun guard => openHead (.left guard),y,g,v,act,lt,by omega,zeros⟩

end FrontierResearch.SingleLinked1215

import FrontierResearch.SingleLinked1215Second

/-! Which computation starts on the original linked list? -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

theorem sameLive (h : SameAction q p) (v : Live rule p) : Live rule q := by
  induction h with
  | here => exact v
  | step d _ ih =>
    obtain ⟨_,_,a⟩ := v
    obtain ⟨_,_,b⟩ := take d a
    exact ih ⟨_,_,b⟩
  | inner _ k _ ih => exact ih ((livePair v).resolve_right k)

variable {f : Raw} {o : List Raw} {d u v : Nat}

/-- When all the receivers above this one act uniformly, this very
receiver must be live and handle the terminal on the second computation. -/
theorem front (h : Flat t e s r i j m k)
    (g : AtLoss t t a b f s l o r j d u v) (same : SameAction (.u ⋄ a ⋄ b) t) :
    ∃ r' l' j' k', Defect t a b (i+j) l o r' l' s u j' k' := by
  have cost := g.cost
  have live := (livePair (sameLive same ⟨_,_,h.act⟩)).resolve_left g.dead
  have act : On rule (Q t) s (j+m) := .right h.inner h.act
  obtain ⟨_,_,le,pass,len⟩ := keepMax h.least (by omega) h.outer act h.gainOne same
  cases casesPass pass with
  | step d => exact (stuckU d).elim
  | inner x y => exact (receiverDead h.least h.earlier (by omega) x y act len live).elim
  | endBlock p w =>
    have l := (upper h.least (by omega) p (along w act)).1
    have b := walkUpper h.least (by omega) w act
    have pos := stepsCost h.outer
    exact ⟨_,_,_,_,by omega,live,g.dead,g.receiver,g.length,p,by omega,
      ⟨_,_,w,by omega⟩,lossShape g,g.fast,g.clearHead,_,_,_,by omega,g.finish,g.top,h.act⟩

/-- The last lift, if present, reaches the whole application at the
zero-gain receiver. It need not be a lift at the receiver itself. -/
theorem priced (h : Flat t e s r i j m k)
    (g : AtLoss t t a b f s l o r j d u v)
    (p : LastZero (.u ⋄ a ⋄ b ⋄ t) (Q t) s l) :
    ∃ n, n<i ∧ Zeros (b ⋄ (a ⋄ t) ⋄ R t) l (n+d) (u+(v+m)) := by
  obtain ⟨_,_,_,lt,w⟩ := h.direct
  have cost := g.cost
  exact ⟨_,lt,zerosOf h.least h.earlier (by omega) w
    (pursue p (.more fire .done)) g.descent (.left (.right g.receiver (.right g.finish h.act)))⟩

def SplitFlat (t : Raw) (s r : List Raw) (i j m : Nat) :=
  ∃ a b f l o d u v, AtLoss t t a b f s l o r j d u v ∧
    ((SameAction (.u ⋄ a ⋄ b) t ∧ s=l ∧
       ∃ r' l' j' k', Defect t a b (i+j) l o r' l' s u j' k') ∨
     (LastZero (.u ⋄ a ⋄ b ⋄ t) (Q t) s l ∧
       ∃ n, n<i ∧ Zeros (b ⋄ (a ⋄ t) ⋄ R t) l (n+d) (u+(v+m))))

theorem secondFlat (h : Flat t e s r i j m k) : SplitFlat t s r i j m := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := balanceFlat h
  refine ⟨_,_,_,_,_,_,_,_,g,?_⟩
  rcases g.stripped with ⟨same,eq⟩|p
  · exact .inl ⟨same,eq,front h g same⟩
  exact .inr ⟨p,priced h g p⟩

end FrontierResearch.SingleLinked1215

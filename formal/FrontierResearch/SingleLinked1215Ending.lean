import FrontierResearch.SingleLinked1215Change

/-! Identify the last first slot of every minimal encounter. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

/-- End of a chain of first slots and head steps. -/
inductive Under (q : Raw) : Raw → Prop
  | here : Under q q
  | step {p v : Raw} : Step rule p v → Under q v → Under q p
  | inner {a b : Raw} : Under q a → Under q (.u ⋄ a ⋄ b)

theorem ending (h : Stem p) :
    (∃ d, Under (.k ⋄ d) p) ∨ (∃ d, Under (.u ⋄ d) p) := by
  induction h with
  | k => exact .inl ⟨_,.here⟩
  | u => exact .inr ⟨_,.here⟩
  | step d _ ih =>
    rcases ih with ⟨_,u⟩|⟨_,u⟩
    · exact .inl ⟨_,.step d u⟩
    exact .inr ⟨_,.step d u⟩
  | pair _ ih =>
    rcases ih with ⟨_,u⟩|⟨_,u⟩
    · exact .inl ⟨_,.inner u⟩
    exact .inr ⟨_,.inner u⟩

theorem underSlot (h : LeftChain p a b) (k : Under (.k ⋄ q) p) :
    Under (.k ⋄ q) a := by
  induction h with
  | root =>
    cases k with
    | step d => exact (stuckU d).elim
    | inner h => exact h
  | step d _ ih =>
    cases k with
    | here => exact (stuckK d).elim
    | step f g => cases SingleSuffix.unique d f;exact ih g
    | inner => exact (stuckU d).elim
  | inner _ ih =>
    cases k with
    | step d => exact (stuckU d).elim
    | inner h => exact ih h

theorem constantChain (h : Under (.k ⋄ q) p) :
    Change t (p ⋄ t) (p ⋄ z) := by
  induction h with
  | here => exact .erased (.same q)
  | step d _ ih => exact .sync (.left d) (.left d) ih
  | inner _ ih =>
    exact .sync fire fire (.pair (.pair (.same _) ih) (.wall (.core (.feed .root))))

theorem endU (h : Junction t x e s r l i j m k n) :
    ∃ d, Under (.u ⋄ d) t := by
  rcases ending (peakStem h.peak) with ⟨_,f⟩|u
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,chain,v,_⟩ := priceQ h
    exact (v.fixed (constantChain (underSlot chain f))).elim
  exact u

theorem liveEnd (g : Under (.u ⋄ v) p) (h : Tier p e n) : Live rule v := by
  induction g generalizing n e with
  | here =>
    obtain ⟨_,act⟩ := tierOn h
    rcases parts act with w|⟨_,_,_,_,_,a⟩
    · cases w
    exact ⟨_,_,a⟩
  | step d _ ih =>
    obtain ⟨_,_,f⟩ := tierStep d h
    exact ih f
  | inner _ ih =>
    cases e with
    | nil =>
      obtain ⟨_,a⟩ := tierOn h
      exact (idleU a).elim
    | cons _ _ =>
      obtain ⟨_,_,_,_,_,_,f⟩ := tierPair h
      exact ih f


open SingleArity renaming trans → chase

theorem actsInner (u : Acts b .k) (h : Acts a p) : Acts (.u ⋄ a ⋄ b) p := by
  intro z
  exact .more fire (chase (SingleSuffix.left (u _) _) (.more .k (h _)))

inductive SameAction (q : Raw) : Raw → Prop
  | here : SameAction q q
  | step {p v : Raw} : Step rule p v → SameAction q v → SameAction q p
  | inner {a b : Raw} : Acts b .k → ¬Live rule b →
      SameAction q a → SameAction q (.u ⋄ a ⋄ b)

theorem actsSame (v : SameAction q p) : Acts p q := by
  induction v with
  | here => exact fun _ => .done
  | step d _ ih => exact fun z => .more (.left d) (ih z)
  | inner h _ _ ih => exact actsInner h ih

theorem keepMax (no : ¬Earn N) (le : i≤N) (pass : Pass rule p x e s i)
    (act : On rule x s m) (hi : e.length=s.length+1) (h : SameAction q p) :
    ∃ r n, n≤i ∧ Pass rule q x r s n ∧ r.length=s.length+1 := by
  induction h generalizing e i with
  | here => exact ⟨_,_,by omega,pass,hi⟩
  | step d _ ih =>
    obtain ⟨_,rfl,g⟩ := needed d pass
    obtain ⟨_,_,_,f,l⟩ := ih (by omega) g hi
    exact ⟨_,_,by omega,f,l⟩
  | inner u _ _ ih =>
    cases casesPass pass with
    | step d => exact (stuckU d).elim
    | inner f g =>
      have a := (upper no (by omega) f (.right g act)).1
      rw [List.length_cons] at a
      have b := (upper no (by omega) g act).1
      obtain ⟨_,_,_,w,k⟩ := ih (by omega) g (by omega)
      exact ⟨_,_,by omega,w,k⟩
    | endBlock f _ => exact (excludes ⟨_,u _⟩ f).elim

/-- In the first alternative the chain used uniform K at each
receiver. In the second there is an actual last lift into the endpoint. -/
def Strip (t p q : Raw) (e r : List Raw) :=
  (SameAction q p ∧ e=r) ∨ LastZero (q ⋄ t) (p ⋄ t) e r

theorem stripStep (u : Strip t p q e r) (d : Step rule a p) : Strip t a q e r := by
  rcases u with ⟨h,rfl⟩|h
  · exact .inl ⟨.step d h,rfl⟩
  exact .inr (carry (.step (.left d) .here) h)

theorem stripInner (u : Strip t a q s r)
    (h : Fold (a ⋄ t) (b ⋄ (a ⋄ t) ⋄ R t) e s i)
    (g : AlwaysK b e s ∨ LastZero (a ⋄ t) (b ⋄ (a ⋄ t) ⋄ R t) e s) :
    Strip t (.u ⋄ a ⋄ b) q e r := by
  rcases u with ⟨acts,rfl⟩|v
  · rcases g with k|late
    · exact .inl ⟨.inner k.acts k.dead acts,k.same⟩
    exact .inr (carry (.step fire .here) (pursue late (actsSame acts t)))
  exact .inr (carry (.step fire h) v)

theorem lastSide (no : ¬Earn N) (free : ¬Encounter N) (lt : n<N)
    (clear : ∀ {q}, Step rule (p ⋄ t) q → ¬Wall t q)
    (h : Side t p e n) (source : Source (p ⋄ t) e k) (chain : Under (.u ⋄ v) p) :
    ∃ s i j, i+j≤n ∧ Side t (.u ⋄ v) s j ∧
      Fold (.u ⋄ v ⋄ t) (p ⋄ t) e s i ∧ Strip t p (.u ⋄ v) e s := by
  induction chain generalizing e n k with
  | here => exact ⟨_,_,_,by omega,h,.here,.inl ⟨.here,rfl⟩⟩
  | step d _ ih =>
    obtain ⟨_,_,g⟩ := sideStep h d
    have f : Fold _ (_ ⋄ t) e e 1 := .step (.left d) .here
    obtain ⟨_,_,_,le,y,w,u⟩ := ih (by omega) (fun z bad => clear (.left d) (.step z bad))
      g (moveSource source f)
    exact ⟨_,_,_,by omega,y,.step (.left d) w,stripStep u d⟩
  | @inner a b _ ih =>
    obtain ⟨_,_,_,len,r,eq,g⟩ := sidePair no free lt h
    obtain ⟨_,act⟩ := sideOn g
    have f : Fold (b ⋄ (a ⋄ t) ⋄ R t) (.u ⋄ a ⋄ b ⋄ t) e e 1 := .step fire .here
    have w : Wall t (R t) := .core (.feed .root)
    have v₀ := (peaks no free).1 (by omega) r act (by rw [List.length_cons,eq])
    have proceed := (press no free (by omega) v₀ act w).resolve_left (clear fire)
    have move := moveSource source f
    have rule' := pay no free (by omega) r act eq.symm w (clear fire) move
    obtain ⟨_,_,_,le,y,d,u⟩ := ih (by omega)
      (fun z bad => clear fire (foldWall proceed (.step z bad))) g (moveSource move proceed)
    exact ⟨_,_,_,by omega,y,.step fire (.join proceed d),stripInner u proceed rule'⟩

end FrontierResearch.SingleLinked1215

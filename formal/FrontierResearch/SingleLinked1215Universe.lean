import FrontierResearch.SingleLinked1215Catalogue

/-! Enumerate all bodies with a given word of older parameters and a
given count of the newest parameter. Cuts are uniquely recovered from the left child. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open LastBlock (basis)
open TriadRows (Row hole)
open SingleShape (letter word once)
open SingleDecision (copies)

def tips : List Bool → Nat → List Row
  | [],1 => [hole]
  | [i],0 => [letter i]
  | _,_ => []

def cuts (w : List Bool) (d : Nat) : List (Nat × Nat) :=
  (List.range (w.length+1)).flatMap fun i => (List.range (d+1)).map (Prod.mk i)

def forks (xs ys : List Row) := xs.flatMap fun a => ys.map (Body.fork a)

/-- Bound by the total number of leaves, never by the size of a
prospective combinator program. -/
def pool : Nat → List Bool → Nat → List Row
  | 0,_,_ => []
  | n+1,w,d =>
    if w.length+d≤n+1 then
      tips w d ++ (cuts w d).flatMap fun c =>
        forks (pool n (w.take c.1) c.2) (pool n (w.drop c.1) (d-c.2))
    else []

variable {w : List Bool} {d : Nat} {c : Row}

theorem fitsCut : (i,j) ∈ cuts w d ↔ i≤w.length ∧ j≤d := by
  simp [cuts,List.mem_flatMap,List.mem_map,Nat.lt_succ_iff]

theorem inForks {xs ys : List Row} :
    c ∈ forks xs ys ↔ ∃ p q, p ∈ xs ∧ q ∈ ys ∧ c = .fork p q := by
  constructor
  · intro h
    obtain ⟨_,a,u⟩ := List.mem_flatMap.mp h
    obtain ⟨_,b,rfl⟩ := List.mem_map.mp u
    exact ⟨_,_,a,b,rfl⟩
  rintro ⟨_,_,a,b,rfl⟩
  exact List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,rfl⟩⟩

theorem inTip (h : c ∈ tips w d) : word c=w ∧ copies c=d ∧ ∃ a, c=.leaf a := by
  unfold tips at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl,rfl,_,rfl⟩
  · obtain rfl := List.mem_singleton.mp h
    rename_i i
    cases i <;> exact ⟨rfl,rfl,_,rfl⟩
  contradiction

theorem tipHit (a : V 3) :
    Body.leaf a ∈ tips (word (.leaf a)) (copies (.leaf a)) := by
  match a with
  | none | some none | some (some none) => exact .head _

theorem atLeastOne (c : Row) : 1≤(word c).length+copies c := by
  induction c with
  | leaf a =>
    match a with
    | none | some none | some (some none) => exact Nat.le_refl _
  | fork a b l r => rw [word,List.length_append,copies];omega

theorem universeSound (h : c ∈ pool n w d) : word c=w ∧ copies c=d := by
  induction n generalizing c w d with
  | zero => cases h
  | succ n ih =>
    rw [pool] at h
    split at h
    · rcases List.mem_append.mp h with a|b
      · obtain ⟨x,y,_⟩ := inTip a
        exact ⟨x,y⟩
      obtain ⟨⟨i,j⟩,f,g⟩ := List.mem_flatMap.mp b
      obtain ⟨l,r⟩ := fitsCut.mp f
      obtain ⟨p,q,u,v,rfl⟩ := inForks.mp g
      obtain ⟨u₁,u₂⟩ := ih u
      obtain ⟨v₁,v₂⟩ := ih v
      rw [word,copies,u₁,u₂,v₁,v₂,List.take_append_drop]
      exact ⟨rfl,Nat.add_sub_of_le r⟩
    contradiction

theorem universeComplete (le : (word c).length+copies c≤n) :
    c ∈ pool n (word c) (copies c) := by
  induction n generalizing c with
  | zero => have := atLeastOne c;apply False.elim;omega
  | succ n ih =>
    rw [pool,if_pos le]
    cases c with
    | leaf a => exact List.mem_append_left _ (tipHit a)
    | fork p q =>
      have f := atLeastOne p
      have g := atLeastOne q
      rw [word,List.length_append,copies] at le
      rw [word,copies]
      refine List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨((word p).length,copies p),fitsCut.mpr ⟨by rw [List.length_append];omega,by omega⟩,?_⟩)
      simp only [List.take_left,List.drop_left,Nat.add_sub_cancel_left]
      exact inForks.mpr ⟨_,_,ih (c:=p) (by omega),ih (c:=q) (by omega),rfl⟩


theorem separated {α β : Type} {xs : List α} {f : α → List β}
    (h : xs.Nodup) (each : ∀ i, i ∈ xs → (f i).Nodup)
    (uniq : ∀ i, i ∈ xs → ∀ j, j ∈ xs → ∀ a, a ∈ f i → a ∈ f j → i=j) :
    (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨each, List.Pairwise.imp_of_mem ?_ h⟩
  intro i j hi hj ne a ha b hb eq
  subst b
  exact ne (uniq i hi j hj a ha hb)

theorem distinctMap {α β : Type} {xs : List α} {f : α → β}
    (h : xs.Nodup) (inj : ∀ i j, f i=f j → i=j) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (inj _ _ eq)) h)

/-- A direct constructive proof avoids the choice used by the
library's general lemma on arithmetic progressions. -/
theorem uniqueRange {n : Nat} : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ]
    refine List.nodup_append.mpr ⟨ih,by simp,?_⟩
    intro a h b g eq
    obtain rfl := List.mem_singleton.mp g
    exact (Nat.ne_of_lt (List.mem_range.mp h)) eq

theorem cutsUnique (w : List Bool) (d : Nat) : (cuts w d).Nodup := by
  apply separated uniqueRange
  · exact fun _ _ => distinctMap uniqueRange (fun _ _ h => by injection h)
  intro i _ j _ a f g
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp f
  obtain ⟨_,_,eq⟩ := List.mem_map.mp g
  injection eq with h
  exact h.symm

theorem forksUnique {xs ys : List Row} (u : xs.Nodup) (v : ys.Nodup) :
    (forks xs ys).Nodup := by
  apply separated u
  · exact fun _ _ => distinctMap v (fun _ _ h => by injection h)
  intro i _ j _ a f g
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp f
  obtain ⟨_,_,eq⟩ := List.mem_map.mp g
  injection eq with h
  exact h.symm

theorem universeUnique (n : Nat) (w : List Bool) (d : Nat) :
    (pool n w d).Nodup := by
  induction n generalizing w d with
  | zero => exact .nil
  | succ n ih =>
    rw [pool]
    split
    · apply List.nodup_append.mpr
      refine ⟨?_,?_,?_⟩
      · unfold tips
        split <;> simp
      · apply separated (cutsUnique _ _)
        · exact fun _ _ => forksUnique (ih _ _) (ih _ _)
        rintro ⟨i,j⟩ f ⟨k,l⟩ g a h u
        obtain ⟨b,_⟩ := fitsCut.mp f
        obtain ⟨c,_⟩ := fitsCut.mp g
        obtain ⟨x,y,hx,_,rfl⟩ := inForks.mp h
        obtain ⟨p,q,hp,_,eq⟩ := inForks.mp u
        injection eq with a _
        subst p
        obtain ⟨w₁,d₁⟩ := universeSound hx
        obtain ⟨w₂,d₂⟩ := universeSound hp
        have same := congrArg List.length (w₁.symm.trans w₂)
        simp only [List.length_take,Nat.min_eq_left b,Nat.min_eq_left c] at same
        exact Prod.ext same (d₁.symm.trans d₂)
      intro a h b g eq
      obtain ⟨_,_,_,rfl⟩ := inTip h
      obtain ⟨_,_,u⟩ := List.mem_flatMap.mp g
      obtain ⟨_,_,_,_,rfl⟩ := inForks.mp u
      cases eq
    exact .nil

end FrontierResearch.SingleLinked1215

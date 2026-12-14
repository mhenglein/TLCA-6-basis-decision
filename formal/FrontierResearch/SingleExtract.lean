import FrontierResearch.SingleProbe

/-! Extraction of the source of a bare head. The term being tracked
can be copied, ignored and activated by arbitrary other arguments.
Every live copy retains the same marking of its leaves. -/
namespace FrontierResearch.SingleExtract
open SingleTrace SingleStack
open TriadRows (Row)

def stack (p : Raw) : List Raw → Raw
  | [] => p
  | a :: l => stack (p ⋄ a) l

theorem stack_append (p : Raw) (s t : List Raw) :
    stack p (s ++ t) = stack (stack p s) t := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => exact ih _

theorem stack_step (h : Step c p q) (s : List Raw) : Step c (stack p s) (stack q s) := by
  induction s generalizing p q with
  | nil => exact h
  | cons a s ih => exact ih (.left h)

theorem remains (s : List Raw) (h : startsX p) : startsX (stack p s) := by
  induction s generalizing p with
  | nil => exact h
  | cons a s ih => exact ih (p := p ⋄ a) h

theorem nonempty (p a : Raw) (s : List Raw) : stack (p ⋄ a) s ≠ X := by
  induction s generalizing p a with
  | nil => intro h; cases h
  | cons _ _ ih => exact ih _ _

def Every (P : Raw → Prop) (l : List Raw) := ∀ t ∈ l, P t

theorem nil (p : Raw → Prop) : Every p [] := by intro _ e; cases e

theorem push (a : P t) (h : Every P l) : Every P (t :: l) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | e
  · exact a
  · exact h _ e

theorem pop (h : Every P (t :: l)) : P t ∧ Every P l :=
  ⟨h _ (.head _),fun _ e => h _ (.tail _ e)⟩

inductive End (c : Row) : Raw → Nat → Prop
  | done : End c X 0
  | more {p q n} : Step c p q → End c q n → End c p (n+1)

theorem count (h : Path c p X) : ∃ n, End c p n := by
  generalize e : X = x at h
  induction h with
  | done => cases e; exact ⟨_,.done⟩
  | more m _ ih =>
    obtain ⟨n,r⟩ := ih e
    exact ⟨_,.more m r⟩

theorem path (h : End c p n) : Path c p X := by
  induction h with
  | done => exact .done
  | more m _ ih => exact .more m ih

theorem remove (m : Step c p q) (h : End c p n) :
    ∃ i, n = i+1 ∧ End c q i := by
  cases h with
  | done => exact (stuck m rfl).elim
  | more s r =>
    cases SingleSuffix.unique m s
    exact ⟨_,rfl,r⟩

inductive Split : Raw → Raw → Raw → Prop
  | left : Split X X F
  | right : Split X F X
  | other : Split F F F
  | k : Split .k .k .k
  | u : Split .u .u .u
  | ap {p q r s t w} : Split p q r → Split s t w → Split (p ⋄ s) (q ⋄ t) (r ⋄ w)

def erase : Raw → Raw
  | .name _ => F
  | .k => .k
  | .u => .u
  | a ⋄ b => erase a ⋄ erase b

theorem erased (p : Raw) : old (erase p) := by
  induction p with
  | name => exact fun h => nomatch h
  | k | u => trivial
  | ap _ _ a b => exact ⟨a,b⟩

theorem choose (p : Raw) : Split p p (erase p) ∧ Split p (erase p) p := by
  induction p with
  | name i =>
    match i with
    | none => exact ⟨.left,.right⟩
    | some none => exact ⟨.other,.other⟩
  | k => exact ⟨.k,.k⟩
  | u => exact ⟨.u,.u⟩
  | ap _ _ a b => exact ⟨.ap a.1 b.1,.ap a.2 b.2⟩

theorem body (v : Split a a' a'') (w : Split b b' b'') (hz : Split z z' z'') (d : Row) :
    Split (run a b z d) (run a' b' z' d) (run a'' b'' z'' d) := by
  induction d with
  | leaf i => match i with
    | none => exact hz
    | some none => exact w
    | some (some none) => exact v
  | fork _ _ f g => exact .ap f g

theorem simulate (s : Step c p q) (h : Split p a b) :
    ∃ a' b', Step c a a' ∧ Step c b b' ∧ Split q a' b' := by
  induction s generalizing a b with
  | left _ ih =>
    cases h with
    | ap v w =>
      obtain ⟨_,_,i,j,t⟩ := ih v
      exact ⟨_,_,.left i,.left j,.ap t w⟩
  | k =>
    cases h with
    | ap ha _ =>
      cases ha with
      | ap tag v => cases tag; exact ⟨_,_,.k,.k,v⟩
  | u =>
    cases h with
    | ap ha r =>
      cases ha with
      | ap hb q =>
        cases hb with
        | ap tag p => cases tag; exact ⟨_,_,.u,.u,body p q r c⟩

theorem split_end (e : End c p n) (s : Split p a b) : End c a n ∨ End c b n := by
  induction e generalizing a b with
  | done => cases s with
    | left => exact .inl .done
    | right => exact .inr .done
  | more m _ ih =>
    obtain ⟨_,_,i,j,t⟩ := simulate m s
    exact (ih t).imp (.more i) (.more j)

theorem split_stack (s : Split p a b) (l : List Raw) :
    Split (stack p l) (stack a (l.map erase)) (stack b l) := by
  induction l generalizing p a b with
  | nil => exact s
  | cons w l ih => exact ih (.ap s (choose w).2)

inductive Store (q : Raw) : Raw → Prop
  | source : Store q q
  | plain {p} : old p → Store q p
  | ap {p t} : Store q p → Store q t → Store q (p ⋄ t)

/-- The operator is outside a stored copy. -/
inductive Ready (q : Raw) : Raw → Prop
  | plain {p} : old p → Ready q p
  | ap {p t} : Ready q p → Store q t → Ready q (p ⋄ t)

theorem parts (h : Ready q (a ⋄ b)) : Ready q a ∧ Store q b := by
  cases h with
  | plain e => exact ⟨.plain e.1,.plain e.2⟩
  | ap p t => exact ⟨p,t⟩

theorem unroll (h : Store q p) :
    Ready q p ∨ ∃ l, p = stack q l ∧ Every (Store q) l := by
  induction h with
  | source => exact .inr ⟨[],rfl,nil _⟩
  | plain e => exact .inl (.plain e)
  | @ap p t _ a ih _ =>
    rcases ih with v | ⟨l,rfl,w⟩
    · exact .inl (.ap v a)
    refine .inr ⟨l ++ [t],by rw [stack_append]; rfl,?_⟩
    intro z h
    rcases List.mem_append.mp h with h | h
    · exact w _ h
    · cases List.mem_singleton.mp h; exact a

theorem ready (ha : old a) (h : Every (Store q) l) : Ready q (stack a l) := by
  have go (p : Raw) (v : Ready q p) : Ready q (stack p l) := by
    induction l generalizing p with
    | nil => exact v
    | cons _ _ ih => exact ih (pop h).2 _ (.ap v (pop h).1)
  exact go a (.plain ha)

theorem store_body (d : Row) (ha : Store q a) (hb : Store q b) (hz : Store q z) :
    Store q (run a b z d) := by
  induction d with
  | leaf i => match i with
    | none => exact hz
    | some none => exact hb
    | some (some none) => exact ha
  | fork _ _ f g => exact .ap f g

theorem keep (s : Step c p r) (h : Ready q p) : Store q r := by
  induction s with
  | left _ ih => exact .ap (ih (parts h).1) (parts h).2
  | k => exact (parts (parts h).1).2
  | u =>
    obtain ⟨ab,z⟩ := parts h
    obtain ⟨a,b⟩ := parts ab
    exact store_body c (parts a).2 b z

def Can (c : Row) (q : Raw) (n : Nat) :=
  ∃ l i, Every old l ∧ i ≤ n ∧ End c (stack q l) i

theorem raise (h : Can c q n) (e : n ≤ j) : Can c q j := by
  obtain ⟨l,i,v,b,m⟩ := h
  exact ⟨l,i,v,Nat.le_trans b e,m⟩

theorem extract (e : End c p n) (h : Store q p) : Can c q n := by
  induction n generalizing p with
  | zero =>
    cases e
    cases h with
    | plain e => exact (e rfl).elim
    | source => exact ⟨[],0,nil _,Nat.le_refl _,.done⟩
  | succ n ih =>
    have take {p} (s : End c p (n+1)) (h : Ready q p) : Can c q (n+1) := by
      cases s with
      | more m v => exact raise (ih v (keep m h)) (Nat.le_succ _)
    rcases unroll h with v | ⟨l,rfl,w⟩
    · exact take e v
    rcases split_end e (split_stack (choose q).1 l) with v | v
    · refine ⟨_,_,?_,Nat.le_refl _,v⟩
      intro t ht
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      exact erased _
    · exact take v (ready (erased q) w)

theorem apply_old (h : Store q p) (v : Every old l) : Store q (stack p l) := by
  induction l generalizing p with
  | nil => exact h
  | cons _ _ ih => exact ih (.ap h (.plain (pop v).1)) (pop v).2

end FrontierResearch.SingleExtract

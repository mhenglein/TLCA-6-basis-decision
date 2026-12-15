import FrontierResearch.SingleFollowHead

/-! Select one occurrence of a third argument. The cost counts grouped
head contractions up to entry into the occurrence, without examining it. -/
namespace FrontierResearch.SingleArbitrary1215
open SingleTrace SingleExtract SingleFollow
open TriadRows (Row kr gr hole)
open LastBlock (basis)

variable {c d f : Row} {a b p q t z : Raw} {e r s : List Raw} {i : V 3} {n m : Nat}

theorem chain (u : Path c p q) (v : Path c q t) : Path c p t := by
  induction u with
  | done => exact v
  | more h _ ih => exact .more h (ih v)

theorem onStack (u : Path c p q) (e : List Raw) :
    Path c (stack p e) (stack q e) := by
  induction u with
  | done => exact .done
  | more h _ ih => exact .more (stack_step h e) ih

theorem walkPath (w : Walk c a b z d i e r n) :
    Path c (stack (run a b z d) e) (stack (assign a b z i) r) := by
  induction w using Walk.rec
    (motive_1 := fun p t e r _ _ => Path c (stack (p ⋄ t) e) (stack t r)) with
  | step u _ ih => exact .more (stack_step (.left u) _) ih
  | k => exact .more (stack_step .k _) .done
  | u _ ih | one _ ih | two _ ih => exact .more (stack_step .u _) ih
  | here => exact .done
  | left _ ih => exact ih
  | right _ _ ih jh => exact chain ih jh

theorem passPath (w : Pass c p t e r n) :
    Path c (stack (p ⋄ t) e) (stack t r) := by
  induction n generalizing p e with
  | zero => cases w
  | succ j ih =>
    cases w with
    | step v y => exact .more (stack_step (.left v) _) (ih y)
    | k => exact .more (stack_step .k _) .done
    | u y | one y | two y => exact .more (stack_step .u _) (walkPath y)

theorem suffixEmpty (v : Path c t X) (y : Path c (stack t e) X) : e = [] := by
  have sub : ∀ {p q}, Path c p q → Path c p X → Path c q X := by
    intro p q a
    induction a with
    | done => exact id
    | more s _ ih =>
      intro z
      cases z with
      | done => exact (SingleStack.stuck s rfl).elim
      | more t u => cases SingleSuffix.unique s t; exact ih u
  have h := sub (onStack v e) y
  cases e with
  | nil => rfl
  | cons q e =>
    have fixed : ∀ {a}, SingleStack.startsX a → Path c a X → a = X := by
      intro a u k
      cases k with
      | done => rfl
      | more s _ => exact (SingleStack.stuck s u).elim
    exact (nonempty X q e (fixed (remains e (p := X ⋄ q) rfl) h)).elim

/-- Input, stack and payload all vary. Even another copy of X in the
stack cannot replace the occurrence selected by the walk. -/
def Entry (c : Row) (n : Nat) :=
  ∃ a b z e, Path c z X ∧ Walk c a b z c thd e [] n

theorem entryFromLast (h : Pass c p X [] [] n) : ∃ i, Entry c i := by
  induction n generalizing p with
  | zero => cases h
  | succ n ih =>
    cases h with
    | step _ v => exact ih v
    | two a => exact ⟨n,_,_,X,[],.done,a⟩

/-- Even an arbitrary pre-existing name may occur in the test tree. -/
def Returns (c : Row) := ∃ p, old p ∧ Path c (p ⋄ X) X

theorem entryExists (h : Returns c) : ∃ i, Entry c i := by
  obtain ⟨p,oldp,v⟩ := h
  obtain ⟨l,n,g,u⟩ := SingleFollowHead.extract (p := p) (e := []) (r := []) v oldp (nil _)
  cases List.length_eq_zero_iff.mp u
  exact entryFromLast g

theorem leastEntry {P : Prop} (h : ∃ i, Entry c i)
    (f : ∀ n, (∀ j, j < n → ¬ Entry c j) → Entry c n → P) : P := by
  obtain ⟨i,m⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases a : ∃ j, j < i ∧ Entry c j
    · obtain ⟨_,lt,v⟩ := a
      exact ih _ lt v
    exact f i (fun j lt b => a ⟨j,lt,b⟩) m

end FrontierResearch.SingleArbitrary1215

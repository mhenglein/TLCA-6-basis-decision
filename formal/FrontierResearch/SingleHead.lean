import FrontierResearch.SingleSuffix

/-! Two observations of a free head F. In Hit, no extra operands are
allowed. In Later, any finite number of copies of X may be supplied.
Neither observation restricts the number of final operands of F. -/
namespace FrontierResearch.SingleHead
open SingleTrace
open TriadRows (Row)

def atF : Raw → Prop
  | .name i => i = some none
  | .k | .u => False
  | p ⋄ _ => atF p

def Hit (c : Row) (p : Raw) := ∃ q, Path c p q ∧ atF q

def add (p : Raw) : Nat → Raw
  | 0 => p
  | n+1 => add (p ⋄ X) n

def Later (c : Row) (p : Raw) := ∃ n, Hit c (add p n)

theorem stuck (m : Step c p q) : ¬ atF p := by
  induction m with
  | k | u => exact id
  | left _ ih => exact ih

theorem hit_step (s : Step c p q) : Hit c p ↔ Hit c q := by
  constructor
  · rintro ⟨v,t,a⟩
    cases t with
    | done => exact (stuck s a).elim
    | more m r =>
      cases SingleSuffix.unique s m
      exact ⟨_,r,a⟩
  · rintro ⟨_,t,h⟩
    exact ⟨_,.more s t,h⟩

theorem hit_ap (h : Hit c p) (q : Raw) : Hit c (p ⋄ q) := by
  obtain ⟨_,s,a⟩ := h
  exact ⟨_,SingleSuffix.left s q,a⟩

theorem add_step (s : Step c p q) (n : Nat) : Step c (add p n) (add q n) := by
  induction n generalizing p q with
  | zero => exact s
  | succ _ ih => exact ih (.left s)

theorem later_step (s : Step c p q) : Later c p ↔ Later c q := by
  exact ⟨fun ⟨n,a⟩ => ⟨n,(hit_step (add_step s n)).mp a⟩,
    fun ⟨n,a⟩ => ⟨n,(hit_step (add_step s n)).mpr a⟩⟩

theorem earlier (h : Later c (p ⋄ X)) : Later c p := by
  obtain ⟨n,v⟩ := h
  exact ⟨n+1,v⟩

theorem no_hit (a : SingleStack.startsX p) : ¬ Hit c p := by
  rintro ⟨v,t,h⟩
  have x := SingleStack.fixed t a
  clear t
  induction v with
  | name i => cases x; cases h
  | k | u => exact h
  | ap _ _ f _ => exact f h x

theorem no_later (a : SingleStack.startsX p) : ¬ Later c p := by
  rintro ⟨n,h⟩
  have same (m : Nat) (t : Raw) (v : SingleStack.startsX t) :
      SingleStack.startsX (add t m) := by
    induction m generalizing t with
    | zero => exact v
    | succ _ ih => exact ih (t ⋄ X) v
  exact no_hit (same n p a) h

/-- Selectively replace X leaves by arbitrary terms, or arbitrary
subtrees by successful terms. Copies need not be identified. -/
inductive Change (D : Raw → Prop) : Raw → Raw → Prop
  | same {p} : Change D p p
  | input {q} : Change D X q
  | win {p q} : D q → Change D p q
  | ap {p p' q q'} : Change D p p' → Change D q q' → Change D (p ⋄ q) (p' ⋄ q')

structure Closed (c : Row) (D : Raw → Prop) : Prop where
  done : ∀ {p}, atF p → D p
  ap : ∀ {p}, D p → ∀ q, D (p ⋄ q)
  back : ∀ {p q}, Step c p q → D q → D p

theorem change_body (v : Change D a a') (w : Change D b b') (h : Change D z z') (d : Row) :
    Change D (run a b z d) (run a' b' z' d) := by
  induction d with
  | leaf i =>
    match i with
    | none => exact h
    | some none => exact w
    | some (some none) => exact v
  | fork _ _ f g => exact .ap f g

theorem decompose (h : Change D (p ⋄ q) r) :
    D r ∨ ∃ a b, r = a ⋄ b ∧ Change D p a ∧ Change D q b := by
  cases h with
  | same => exact .inr ⟨_,_,rfl,.same,.same⟩
  | win v => exact .inl v
  | ap a b => exact .inr ⟨_,_,rfl,a,b⟩

theorem simulate (d : Closed c D) (s : Step c p q) (h : Change D p t) :
    D t ∨ ∃ v, Step c t v ∧ Change D q v := by
  induction s generalizing t with
  | left _ ih =>
    rcases decompose h with v | ⟨_,_,rfl,a,b⟩
    · exact .inl v
    rcases ih a with v | ⟨_,m,r⟩
    · exact .inl (d.ap v _)
    exact .inr ⟨_,.left m,.ap r b⟩
  | k =>
    rcases decompose h with v | ⟨_,_,rfl,a,_⟩
    · exact .inl v
    rcases decompose a with v | ⟨_,_,rfl,b,r⟩
    · exact .inl (d.ap v _)
    cases b with
    | same => exact .inr ⟨_,.k,r⟩
    | win v => exact .inl (d.ap (d.ap v _) _)
  | u =>
    rcases decompose h with v | ⟨_,_,rfl,a,hz⟩
    · exact .inl v
    rcases decompose a with v | ⟨_,_,rfl,b,hb⟩
    · exact .inl (d.ap v _)
    rcases decompose b with v | ⟨_,_,rfl,e,ha⟩
    · exact .inl (d.ap (d.ap v _) _)
    cases e with
    | same => exact .inr ⟨_,.u,change_body ha hb hz c⟩
    | win v => exact .inl (d.ap (d.ap (d.ap v _) _) _)

theorem preserve_head (d : Closed c D) (h : Change D p q) (s : atF p) : D q := by
  induction h with
  | same => exact d.done s
  | input => cases s
  | win a => exact a
  | ap _ _ f _ => exact d.ap (f s) _

theorem transport (d : Closed c D) (h : Hit c p) (a : Change D p q) : D q := by
  obtain ⟨_,s,v⟩ := h
  induction s generalizing q with
  | done => exact preserve_head d a v
  | more m _ ih =>
    rcases simulate d m a with b | ⟨_,r,g⟩
    · exact b
    exact d.back r (ih g v)

theorem hit_closed (c : Row) : Closed c (Hit c) :=
  ⟨fun h => ⟨_,.done,h⟩,hit_ap,fun s => (hit_step s).mpr⟩

theorem change_add (a : Change D p q) (n : Nat) : Change D (add p n) (add q n) := by
  induction n generalizing p q with
  | zero => exact a
  | succ _ ih => exact ih (.ap a .same)

theorem later_ap (h : Later c p) (q : Raw) : Later c (p ⋄ q) := by
  obtain ⟨n,v⟩ := h
  cases n with
  | zero => exact ⟨0,hit_ap v q⟩
  | succ n =>
    exact ⟨n,transport (hit_closed c) v (change_add (p := p ⋄ X) (.ap .same .input) n)⟩

theorem later_closed (c : Row) : Closed c (Later c) :=
  ⟨fun h => ⟨0,_,.done,h⟩,later_ap,fun s => (later_step s).mpr⟩

theorem strip (h : Later c (add p n)) : Later c p := by
  induction n generalizing p with
  | zero => exact h
  | succ _ ih => exact earlier (ih (p := p ⋄ X) h)

theorem replace (h : Later c p) (a : Change (Later c) p q) : Later c q := by
  obtain ⟨n,v⟩ := h
  exact strip (p := q) (n := n) (transport (later_closed c) v (change_add a n))

end FrontierResearch.SingleHead

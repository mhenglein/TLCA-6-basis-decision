import FrontierResearch.SingleCriterion

/-! A finite guard test for arbitrary occurrence counts. For a particular
choice of the inputs, an immediate operand can be protected or bare.
A bare head makes any application protected. -/
namespace FrontierResearch.SingleGuard
open SingleTrace SingleStack
open TriadRows (Row)
open LastBlock (basis)

inductive Kind
  | safe
  | bare
  | dead
  | weak
  | unknown

def check : Kind → Raw → Prop
  | .safe => protectedX
  | .bare => fun p => p = X
  | .dead => fun p => startsX p ∧ protectedX p
  | .weak => loose
  | .unknown => fun _ => True

def join : Kind → Kind → Kind
  | .bare, _ | .dead, _ => .dead
  | .safe, .safe | .safe, .dead => .safe
  | .safe, .bare | .weak, .safe | .weak, .dead | .weak, .bare => .weak
  | _, _ => .unknown

theorem use_join (h : check g p) (t : check d q) : check (join g d) (p ⋄ q) := by
  cases g with
  | bare =>
    change p = X at h
    subst p
    exact ⟨rfl,.inl rfl⟩
  | dead => exact ⟨h.1,.inl h.1⟩
  | unknown => trivial
  | safe =>
    cases d with
    | safe => exact .inr ⟨h,t⟩
    | dead => exact .inr ⟨h,t.2⟩
    | bare => exact .inr ⟨arg_loose (.inl h),.inr t⟩
    | weak | unknown => trivial
  | weak =>
    cases d with
    | safe => exact .inr ⟨h,.inl t⟩
    | dead => exact .inr ⟨h,.inl t.2⟩
    | bare => exact .inr ⟨h,.inr t⟩
    | weak | unknown => trivial

def scan (a b z : Kind) : Row → Kind
  | .leaf none => z
  | .leaf (some none) => b
  | .leaf (some (some none)) => a
  | .fork p q => join (scan a b z p) (scan a b z q)

theorem read (c : Row) (ha : check l a) (hb : check m b) (hz : check n z) :
    check (scan l m n c) (run a b z c) := by
  induction c with
  | leaf i => match i with
    | none => exact hz
    | some none => exact hb
    | some (some none) => exact ha
  | fork _ _ g d => exact use_join g d

def guarded (c : Row) : Bool :=
  match scan .safe .safe .bare c with
  | .safe | .dead => true
  | _ => false

theorem block (h : guarded c) (ha : old a) (hb : old b) : protectedX (run a b X c) := by
  have q := read c (l := .safe) (m := .safe) (n := .bare) (old_protected ha)
    (old_protected hb) (z := X) rfl
  unfold guarded at h
  cases e : scan .safe .safe .bare c <;> rw [e] at h q <;> first | exact q | exact q.2 | contradiction

inductive Outer : Raw → Prop
  | start {p} : old p → Outer (p ⋄ X)
  | done {p} : protectedX p → Outer p

theorem outer_step (h : guarded c) (m : Step c p q) (a : Outer p) : Outer q := by
  cases a with
  | done e => exact .done (protected_step m e)
  | start e =>
    cases m with
    | left s => exact .start (step_old s e)
    | k => exact .done (old_protected e.2)
    | u => exact .done (block h e.1.2 e.2)

theorem guarded_fails (h : guarded c) : ¬ Complete (basis c) := by
  intro v
  obtain ⟨p,e,s⟩ := identity v
  cases preserve (outer_step h) s (.start e) with
  | done a => exact a rfl

def color (b : Bool) := if b then Kind.bare else Kind.safe

def enough : Kind → Bool
  | .unknown => false
  | _ => true

def passes (c : Row) : Bool :=
  [false,true].all fun a => [false,true].all fun b => [false,true].all fun z =>
    enough (scan (color a) (color b) (color z) c)

theorem input (h : arg a) : ∃ b, check (color b) a :=
  h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩)

theorem rule (h : passes c) (ha : arg a) (hb : arg b) (hz : arg z) :
    loose (run a b z c) := by
  have yes (i : Bool) : i ∈ [false,true] := by cases i <;> simp
  obtain ⟨i,hi⟩ := input ha
  obtain ⟨j,hj⟩ := input hb
  obtain ⟨l,hl⟩ := input hz
  simp only [passes,List.all_eq_true] at h
  have e := h i (yes _) j (yes _) l (yes _)
  have v := read c hi hj hl
  cases d : scan (color i) (color j) (color l) c <;> rw [d] at e v
  · exact arg_loose (.inl v)
  · exact arg_loose (.inr v)
  · exact arg_loose (.inl v.2)
  · exact v
  · contradiction

theorem maintain (h : passes c) (s : Step c p q) (v : loose p) : loose q := by
  induction s with
  | k =>
    have a := (v.resolve_left (fun x => x)).1.resolve_left (fun x => x)
    exact arg_loose a.2
  | u =>
    have ab := (v.resolve_left (fun x => x)).1.resolve_left (fun x => x)
    exact rule h (ab.1.resolve_left (fun x => x)).2 ab.2 (v.resolve_left (fun x => x)).2
  | left m ih =>
    obtain ⟨a,b⟩ := v.resolve_left (stuck m)
    exact .inr ⟨ih a,b⟩

theorem fails (h : passes c) : ¬ Complete (basis c) := by
  intro complete
  obtain ⟨p,q,r,o,s,t,u⟩ := twice complete
  have a : loose (p ⋄ X) := .inr ⟨arg_loose (.inl (old_protected o)),.inr rfl⟩
  have b := preserve (maintain h) s a
  rcases (b.resolve_left (by intro e; cases e)).2 with v | rfl
  · have w := preserve protected_step t v
    exact preserve protected_step u (w.resolve_left (by intro e; cases e)).2 rfl
  · cases fixed t rfl

end FrontierResearch.SingleGuard

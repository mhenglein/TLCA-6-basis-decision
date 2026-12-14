import FrontierResearch.SingleTrace

/-! Head and operand tests. They place no bound on the number of times
the ternary rule can be used, including inside an argument to itself. -/
namespace FrontierResearch.SingleStack
open SingleTrace
open TriadRows (Row)
open LastBlock (basis)

def startsX : Raw → Prop
  | .name i => i = none
  | .k | .u => False
  | p ⋄ _ => startsX p

theorem stuck (m : Step c p q) : ¬ startsX p := by
  induction m with
  | k | u => exact id
  | left _ ih => exact ih

theorem fixed (s : Path c p q) (h : startsX p) : startsX q := by
  cases s with
  | done => exact h
  | more m _ => exact (stuck m h).elim

def lastHead : Row → Bool
  | .leaf none => true
  | .leaf (some _) => false
  | .fork s _ => lastHead s

theorem last_starts (h : lastHead c) (hz : startsX z) : startsX (run a b z c) := by
  induction c with
  | leaf v =>
    cases v with
    | none => exact hz
    | some => contradiction
  | fork _ _ f _ => exact f h

/- The only children of an older head have head x. This includes bare x
and arbitrary material obscured by such a head. -/
def hidden : Row → Bool
  | .leaf _ => true
  | .fork s t => lastHead s || (hidden s && lastHead t)

inductive Trail : Raw → Prop
  | before {p} : old p → Trail p
  | finalHead {p} : startsX p → Trail p
  | next {p q} : Trail p → startsX q → Trail (p ⋄ q)

theorem trail_split (h : Trail (p ⋄ q)) (n : ¬ startsX p) :
    Trail p ∧ (old q ∨ startsX q) := by
  cases h with
  | before a => exact ⟨.before a.1,.inl a.2⟩
  | finalHead a => exact (n a).elim
  | next a b => exact ⟨a,.inr b⟩

theorem trail_run (h : hidden d) (ha : old a ∨ startsX a)
    (hb : old b ∨ startsX b) (hz : startsX z) : Trail (run a b z d) := by
  induction d with
  | leaf v =>
    match v with
    | none => exact .finalHead hz
    | some none => exact hb.elim Trail.before Trail.finalHead
    | some (some none) => exact ha.elim Trail.before Trail.finalHead
  | fork p q f _ =>
    simp only [hidden,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with hs | ⟨hp,hq⟩
    · exact .finalHead (last_starts (c := p) hs hz)
    exact .next (f hp) (last_starts hq hz)

theorem trail_step (h : hidden c) (s : Step c p q) (v : Trail p) : Trail q := by
  induction s with
  | k =>
    have a := (trail_split (trail_split v (fun u => u)).1 (fun u => u)).2
    exact a.elim Trail.before Trail.finalHead
  | u =>
    cases v with
    | before a => exact .before (step_old .u a)
    | finalHead a => exact False.elim a
    | next ab z =>
      obtain ⟨ha,hb⟩ := trail_split ab (fun u => u)
      exact trail_run h (trail_split ha (fun u => u)).2 hb z
  | left m ih =>
    cases v with
    | before a => exact .before ⟨step_old m a.1,a.2⟩
    | finalHead a => exact (stuck m a).elim
    | next a b => exact .next (ih a) b

theorem hidden_fails (h : hidden c) : ¬ Complete (basis c) := by
  intro complete
  obtain ⟨p,q,r,o,s,t,u⟩ := twice complete
  have v := preserve (trail_step h) s (.next (.before o) rfl)
  rcases (trail_split v (by intro e; cases e)).2 with a | a
  · have n := preserve step_old u (preserve step_old t a).2
    exact n rfl
  · cases fixed t a

/- Protected occurrences lie below an applied x head. A bare x is
permitted at an immediate operand only. -/
def protectedX : Raw → Prop
  | .name i => i ≠ none
  | .k | .u => True
  | p ⋄ q => startsX p ∨ (protectedX p ∧ protectedX q)

def arg (p : Raw) := protectedX p ∨ p = X

def loose : Raw → Prop
  | p ⋄ q => startsX p ∨ (loose p ∧ arg q)
  | _ => True

theorem old_protected (h : old p) : protectedX p := by
  induction p with
  | name | u | k => exact h
  | ap _ _ f g => exact .inr ⟨f h.1,g h.2⟩

theorem closed_run (c : Row) (ha : protectedX a) (hb : protectedX b)
    (hz : protectedX z) : protectedX (run a b z c) := by
  induction c with
  | leaf v =>
    match v with
    | none => exact hz
    | some none => exact hb
    | some (some none) => exact ha
  | fork _ _ f g => exact .inr ⟨f,g⟩

theorem protected_step (s : Step c p q) (h : protectedX p) : protectedX q := by
  induction s with
  | k => exact (h.resolve_left (fun x => x)).1.resolve_left (fun x => x) |>.2
  | u =>
    have ab := (h.resolve_left (fun x => x)).1.resolve_left (fun x => x)
    exact closed_run c (ab.1.resolve_left (fun x => x)).2 ab.2
      (h.resolve_left (fun x => x)).2
  | left m ih =>
    obtain ⟨f,g⟩ := h.resolve_left (stuck m)
    exact .inr ⟨ih f,g⟩

theorem arg_loose (h : arg p) : loose p := by
  induction p with
  | name | k | u => trivial
  | ap p q f _ =>
    rcases h with a | a
    · rcases a with a | ⟨a,b⟩
      · exact .inl a
      · exact .inr ⟨f (.inl a),.inl b⟩
    · cases a

def pureX : Row → Bool
  | .leaf none => true
  | .leaf (some _) => false
  | .fork p q => pureX p && pureX q

def solid : Row → Bool
  | .leaf _ => false
  | .fork p q => pureX p && pureX q

def guarded : Row → Bool
  | .leaf _ => true
  | .fork p q => (pureX p && pureX q) || (guarded p && solid q)

def shallow : Row → Bool
  | .leaf _ => true
  | .fork p q => shallow p && guarded q

theorem pure_run (h : pureX d) (hz : arg z) :
    protectedX (run a b z d) ∨ run a b z d = X := by
  rcases hz with hz | rfl
  · left
    induction d with
    | leaf v =>
      cases v with
      | none => exact hz
      | some => contradiction
    | fork _ _ f g =>
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
      exact .inr ⟨f s,g t⟩
  · have head (d : Row) (v : pureX d) : lastHead d := by
      induction d with
      | leaf i => cases i <;> exact v
      | fork _ _ f _ => exact f (Bool.and_eq_true_iff.mp v).1
    cases d with
    | leaf i =>
      cases i with
      | none => exact .inr rfl
      | some => contradiction
    | fork p q =>
      exact .inl (.inl (last_starts (head p (Bool.and_eq_true_iff.mp h).1) rfl))

theorem solid_run (h : solid d) (hz : arg z) : protectedX (run a b z d) := by
  cases d with
  | leaf => contradiction
  | fork p q =>
    rcases pure_run (a := a) (b := b) (d := .fork p q) h hz with v | v
    · exact v
    · cases v

theorem guarded_run (h : guarded d) (ha : arg a) (hb : arg b) (hz : arg z) :
    arg (run a b z d) := by
  induction d with
  | leaf v =>
    match v with
    | none => exact hz
    | some none => exact hb
    | some (some none) => exact ha
  | fork p q f _ =>
    simp only [guarded,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨hp,hq⟩ | ⟨hp,hq⟩
    · exact pure_run (Bool.and_eq_true_iff.mpr ⟨hp,hq⟩) hz
    rcases f hp with v | v
    · exact .inl (.inr ⟨v,solid_run hq hz⟩)
    · exact .inl (.inl (v ▸ (rfl : startsX X)))

theorem shallow_run (h : shallow d) (ha : arg a) (hb : arg b) (hz : arg z) :
    loose (run a b z d) := by
  induction d with
  | leaf v =>
    match v with
    | none => exact arg_loose hz
    | some none => exact arg_loose hb
    | some (some none) => exact arg_loose ha
  | fork _ _ f _ =>
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
    exact .inr ⟨f s,guarded_run t ha hb hz⟩

theorem loose_step (h : shallow c) (s : Step c p q) (v : loose p) : loose q := by
  induction s with
  | k =>
    have a := (v.resolve_left (fun x => x)).1.resolve_left (fun x => x)
    exact arg_loose a.2
  | u =>
    have ab := (v.resolve_left (fun x => x)).1.resolve_left (fun x => x)
    exact shallow_run h (ab.1.resolve_left (fun x => x)).2 ab.2
      (v.resolve_left (fun x => x)).2
  | left m ih =>
    obtain ⟨a,b⟩ := v.resolve_left (stuck m)
    exact .inr ⟨ih a,b⟩

theorem shallow_fails (h : shallow c) : ¬ Complete (basis c) := by
  intro complete
  obtain ⟨p,q,r,o,s,t,u⟩ := twice complete
  have a : loose (p ⋄ X) := .inr ⟨arg_loose (.inl (old_protected o)),.inr rfl⟩
  have b := preserve (loose_step h) s a
  rcases (b.resolve_left (by intro e; cases e)).2 with v | rfl
  · have w := preserve protected_step t v
    exact preserve protected_step u (w.resolve_left (by intro e; cases e)).2 rfl
  · cases fixed t rfl

/- No x in the operator of the body. K can only erase the distinguished
operand. A U-step still leaves an x-free operator at the root. -/
def absent : Row → Bool
  | .leaf none => false
  | .leaf (some _) => true
  | .fork p q => absent p && absent q

def lastOnly : Row → Bool
  | .leaf _ => false
  | .fork p _ => absent p

def tail : Raw → Prop
  | p ⋄ _ => old p
  | p => old p

theorem absent_run (h : absent d) (ha : old a) (hb : old b) : old (run a b z d) := by
  induction d with
  | leaf i =>
    match i with
    | none => contradiction
    | some none => exact hb
    | some (some none) => exact ha
  | fork _ _ f g =>
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨f s,g t⟩

theorem tail_step (h : lastOnly c) (s : Step c p q) (a : tail p) : tail q := by
  induction s with
  | @k d v =>
    have b : old d := a.2
    cases d with
    | ap => exact b.1
    | _ => exact b
  | u =>
    cases c with
    | leaf => contradiction
    | fork => exact absent_run h a.1.2 a.2
  | left m _ => exact step_old m a

theorem last_fails (h : lastOnly c) : ¬ Complete (basis c) := by
  intro complete
  obtain ⟨p,a,s⟩ := identity complete
  have n := preserve (tail_step h) s a
  exact n rfl

end FrontierResearch.SingleStack

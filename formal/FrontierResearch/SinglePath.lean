import FrontierResearch.SingleTrace

/-! Occurrence tests. A path automaton can test the first, middle and last
slots independently, even if all three occur repeatedly. -/
namespace FrontierResearch.SinglePath
open SingleTrace
open TriadRows (Row)
open LastBlock (basis)

structure Test (α : Type) where
  left : α → α
  right : α → α
  accepts : α → Prop

def fits (d : Test α) (i : α) : Raw → Prop
  | .name x => x = none → d.accepts i
  | .u | .k => True
  | p ⋄ q => fits d (d.left i) p ∧ fits d (d.right i) q

theorem unmarked (d : Test α) (i : α) (h : old p) : fits d i p := by
  induction p generalizing i with
  | name => exact fun e => (h e).elim
  | u | k => trivial
  | ap _ _ f g => exact ⟨f _ h.1,g _ h.2⟩

/-- Compare every occurrence in the body to the corresponding input path.
The paths into a, b and z on the left side are LLR, LR and R. -/
def respects (d : Test α) (j : V 3 → α) (i : α) : Row → Prop
  | .leaf v => ∀ p, fits d (j v) p → fits d i p
  | .fork s t => respects d j (d.left i) s ∧ respects d j (d.right i) t

def slots (d : Test α) (i : α) : V 3 → α
  | none => d.right i
  | some none => d.right (d.left i)
  | some (some none) => d.right (d.left (d.left i))

theorem substitute (d : Test α) (h : respects d j i c)
    (v : ∀ u, fits d (j u) (assign a b z u)) : fits d i (run a b z c) := by
  induction c generalizing i with
  | leaf u => exact h _ (v u)
  | fork p q f g => exact ⟨f h.1,g h.2⟩

theorem transfer (d : Test α)
    (hk : ∀ i p, fits d (d.right (d.left i)) p → fits d i p)
    (hu : ∀ i, respects d (slots d i) i c)
    (i : α) (s : Step c p q) (h : fits d i p) : fits d i q := by
  induction s generalizing i with
  | k => exact hk _ _ h.1.2
  | u =>
    apply substitute d (hu i)
    intro v
    match v with
    | none => exact h.2
    | some none => exact h.1.2
    | some (some none) => exact h.1.1.2
  | left _ ih => exact ⟨ih _ h.1,h.2⟩

/-- Simultaneously require the identity, exchange and nested-application paths. -/
theorem necessary (d : Test α)
    (hk : ∀ i p, fits d (d.right (d.left i)) p → fits d i p)
    (hu : ∀ i, respects d (slots d i) i c)
    (complete : Complete (basis c)) (i : α) (start : d.accepts (d.right i)) :
    d.accepts i ∧ d.accepts (d.left i) ∧ d.accepts (d.right (d.right i)) := by
  have beginAt (p : Raw) (hp : old p) : fits d i (p ⋄ X) :=
    ⟨unmarked d _ hp,fun _ => start⟩
  have pass (j : α) {p q} (s : Path c p q) : fits d j p → fits d j q :=
    preserve (transfer d hk hu j) s
  obtain ⟨p,a,path⟩ := identity complete
  obtain ⟨q,_,b,ex,_⟩ := exchange complete
  obtain ⟨r,_,_,e,r₁,r₂,r₃⟩ := twice complete
  exact ⟨pass i path (beginAt p a) rfl, (pass i ex (beginAt q b)).1 rfl,
    pass _ r₃ (pass _ r₂ (pass i r₁ (beginAt r e)).2).2 rfl⟩

/-- Remaining budget for right turns minus left turns. -/
def turns : Test Int := ⟨fun i => i+1,fun i => i-1,fun i => 0 ≤ i⟩

def bound (i : Int) : Row → Bool
  | .leaf none => decide (-1 ≤ i)
  | .leaf (some none) => decide (0 ≤ i)
  | .leaf (some (some none)) => decide (1 ≤ i)
  | .fork s t => bound (i+1) s && bound (i-1) t

theorem increase {i j : Int} (le : i ≤ j) (p : Raw) (h : fits turns i p) :
    fits turns j p := by
  induction p generalizing i j with
  | name => exact fun a => Int.le_trans (h a) le
  | k | u => trivial
  | ap _ _ f g =>
    exact ⟨f (Int.add_le_add_right le 1) h.1, g (Int.sub_le_sub_right le 1) h.2⟩

theorem offsets (h : bound j c) (i : Int) :
    respects turns (slots turns i) (i+j) c := by
  induction c generalizing j with
  | leaf v =>
    match v with
    | none | some none | some (some none) =>
      simp only [bound,decide_eq_true_eq] at h
      intro p
      apply increase
      simp only [slots,turns]
      omega
  | fork p q f g =>
    simp only [bound,Bool.and_eq_true] at h
    have a := f h.1
    have b := g h.2
    rw [show i+(j+1) = i+j+1 by omega] at a
    rw [show i+(j-1) = i+j-1 by omega] at b
    exact ⟨a,b⟩

theorem weight (h : bound 0 c) : ¬ Complete (basis c) := by
  intro complete
  have hu (i : Int) := offsets h i
  simp only [Int.add_zero] at hu
  have hk (i : Int) (p : Raw) : fits turns (turns.right (turns.left i)) p → fits turns i p := by
    simp only [turns,Int.add_sub_cancel]
    exact id
  exact (by decide : ¬ (0 : Int) ≤ 1 - 1 - 1)
    (necessary turns hk hu complete 1 (by exact (by decide : (0 : Int) ≤ 1 - 1))).2.2

/-- A second instance checks depth modulo two. K preserves it. -/
def parity : Test Bool := ⟨Bool.not,Bool.not,fun i => i = true⟩

def aligned (j : Bool) : Row → Bool
  | .leaf none | .leaf (some (some none)) => j
  | .leaf (some none) => !j
  | .fork s t => aligned (!j) s && aligned (!j) t

theorem depths (h : aligned j c) (i : Bool) :
    respects parity (slots parity i) (i ^^ j) c := by
  induction c generalizing j with
  | leaf v =>
    match v with
    | none | some none | some (some none) =>
      cases j <;> cases i <;> first | exact fun _ a => a | contradiction
  | fork s t f g =>
    simp only [aligned,Bool.and_eq_true] at h
    have a := f h.1
    have b := g h.2
    rw [show (i ^^ !j) = !(i ^^ j) by cases i <;> cases j <;> rfl] at a b
    exact ⟨a,b⟩

theorem odd (h : aligned false c) : ¬ Complete (basis c) := by
  intro complete
  have hu (i : Bool) : respects parity (slots parity i) i c := by
    cases i <;> exact depths h _
  have hk (i : Bool) (p : Raw) : fits parity (parity.right (parity.left i)) p → fits parity i p := by
    cases i <;> exact id
  have b := (necessary parity hk hu complete false rfl).1
  cases b

end FrontierResearch.SinglePath

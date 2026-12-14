import FrontierResearch.SingleGain

/-! Periods of the set of depths attainable under one binder.
We need only one increase and a few explicit decreases. -/
namespace FrontierResearch.SingleGrade
open T SingleWire SingleLength
open SingleDepth (Has start supply)
open SingleTail (Form row shift ready old_call)
open SingleSeries (pad old_pad)
open LastBlock (basis)
open SingleShift (Period)
open SinglePeriod (sum multiple)

abbrev R (f : Form) := f.rest.length+1
abbrev U (f : Form) := u (n := 1) (row f)
abbrev W (f : Form) := SingleTail.call (n := 1) f
abbrev Known (f : Form) := Old (n := 0) (row f)
abbrev D (f : Form) := Has (row f) 0
abbrev Per (f : Form) := Period (D f)
def High (f : Form) := ∃ d, R f < d ∧ D f d
def Odds (f : Form) := ∀ j, j % 2 = 1 → D f j

variable {f : Form} {a b x y z : T 1}

theorem extra (h : Added x i y) (z : T 1) : Added x (i+1) (y ⬝ z) :=
  .push h (.refl _)

theorem push (h : Conv x y) (z : T 1) : Conv (x ⬝ z) (y ⬝ z) := .ap h (.refl _)
theorem arg (z : T 1) (h : Conv x y) : Conv (z ⬝ x) (z ⬝ y) := .ap (.refl _) h

theorem minus {P : Nat → Prop} (a : Period P d) (b : Period P e) (eq : d = e+j) :
    Period P j := by
  intro i
  have v := a i
  rw [eq,Nat.add_comm e,← Nat.add_assoc] at v
  exact (b (i+j)).symm.trans v

theorem grow (p : Wraps a d) (q : Wraps b t) (eq : d+t = R f+i) :
    Wraps (W f a b) i := by
  intro z
  have v := (q (a ⬝ z)).trans (SingleTail.pad_conv (p z) t)
  rw [← pad_add,Nat.add_comm,eq] at v
  exact remove _ _ (shift v (SingleTail.all f a b z))

theorem add (p : D f d) (q : D f t) (eq : d+t = R f+i) : D f i := by
  obtain ⟨_,a,g⟩ := p
  obtain ⟨_,b,h⟩ := q
  exact ⟨_,old_call a b,grow g h eq⟩

theorem lower (h : High f) (v : ∀ i, D f (i+q) → D f i) : Per f q := by
  cases q with
  | zero => exact fun _ => .rfl
  | succ q =>
    obtain ⟨d,t,p⟩ := h
    have up (i : Nat) (g : D f i) : D f (i+(d-R f-1+1)) := add p g (by omega)
    exact (SingleShift.both up v).2

theorem base (h : High f) : Per f f.rest.length :=
  lower h fun i p => add p (start _ _) (by unfold R; omega)

theorem expose (h : High f) (o : Known f b) (a : Increases b j) : Per f (j+R f) := by
  apply lower h
  rintro i ⟨p,t,e⟩
  refine ⟨_,old_call t o,fun x => ?_⟩
  have v := merge (a (p ⬝ x)) (SingleTail.all f p b x)
  have s := shift (e x) v
  rw [Nat.add_comm i] at s
  exact remove _ _ s

theorem odd (e : Per f 2) : Odds f := by
  intro j b
  have a := (multiple e (e := 2*(j/2)) ⟨_,rfl⟩ 1).mpr (start _ _)
  rwa [show 1+2*(j/2) = j by omega] at a

theorem unit (ok : SingleCopy.allowed f) (d : Per f 1) : Complete (basis (row f)) := by
  have h := (multiple d (e := 2*f.rest.length+1) (Nat.one_dvd _) 1).mpr (start _ _)
  obtain ⟨a,p,g⟩ := h
  apply (SingleCriterion.criterion f).mpr
  exact ⟨ok,SinglePump.represent (ready (old_k _) p)
    (grow (simple_k _) g (by unfold R; omega))⟩

theorem even (ok : SingleCopy.allowed f) (e : Per f 2)
    (a : Per f j) : j % 2 = 0 ∨ Complete (basis (row f)) := by
  by_cases b : j % 2 = 0
  · exact .inl b
  right
  apply unit ok
  exact minus a (multiple e (e := 2*(j/2)) ⟨_,rfl⟩) (by omega)

end FrontierResearch.SingleGrade

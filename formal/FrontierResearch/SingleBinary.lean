import FrontierResearch.SingleTriple

/-! A decoder appends fixed operands. Pair them to stay within the
triple-composition law. The Boolean records an unpaired operand. -/
namespace FrontierResearch.SingleBinary
open T SingleWire SingleLength SingleRear SingleTriple
open SingleShape (Block)
open SingleRetract (eval degrees)
open SingleSeries (pad old_pad)

variable {r : Block} {a b : T 1} {f g h : T 1 → T 1} {i j : Bool}

def Supply (r : Block) : Bool → (T 1 → T 1) → Prop
  | false, f => ∃ p, Known r p ∧ ∀ z, Conv (p ⬝ z) (f z)
  | true, f => ∃ p a, Known r p ∧ Known r a ∧ ∀ z, Conv (p ⬝ z ⬝ a) (f z)

def Reads (r : Block) (i : Bool) (f g : T 1 → T 1) :=
  ∀ b, Supply r b f → Supply r (b ^^ i) g

theorem seq (p : Reads r i f g) (q : Reads r j g h) : Reads r (i ^^ j) f h := by
  intro v t
  have e : (v ^^ i ^^ j) = (v ^^ (i ^^ j)) := by cases v <;> cases i <;> cases j <;> rfl
  rw [← e]
  exact q _ (p _ t)

theorem same (v : ∀ z, Conv (f z) (g z)) : Reads r false f g := by
  intro b h
  cases b with
  | false =>
    obtain ⟨_,a,e⟩ := h
    exact ⟨_,a,fun z => (e z).trans (v z)⟩
  | true =>
    obtain ⟨_,_,a,d,e⟩ := h
    exact ⟨_,_,a,d,fun z => (e z).trans (v z)⟩

variable (s : Kit r)

theorem add (s : Kit r) (ha : Known r a) (f : T 1 → T 1) :
    Reads r true f (fun z => f z ⬝ a) := by
  intro b h
  cases b with
  | false =>
    obtain ⟨_,p,e⟩ := h
    exact ⟨_,_,p,ha,fun z => push (e z) _⟩
  | true =>
    obtain ⟨p,q,hp,hq,e⟩ := h
    refine ⟨_,oldG s (oldL s ha) (oldL s hq) hp,fun z => ?_⟩
    exact (triple s _ _ _ _).trans ((turn s _ _).trans
      (push ((turn s _ _).trans (e z)) _))

def data (s : Kit r) (a b : T 1) := k ⬝ (P s ⬝ a ⬝ b)

theorem left : Reads r true (fun z => data s (f z) (g z)) f := by
  refine seq (add s (old_k _) _) (seq (add s s.keep _) (seq (add s (old_k _) _) (same ?_)))
  intro z
  have e := (push (push (k_two _ k) _) _).trans (push (pair s (f z) (g z) s.e) k)
  exact remove 3 0 (before (extra (extra (extra (.same (s.three _)) _) _) _) e)

theorem right : Reads r false (fun z => data s (f z) (g z)) g := by
  refine seq (add s (old_k _) _) (seq (add s (old_ap (old_k _) (old_k _)) _) (same ?_))
  intro z
  have e := (push (k_two _ k) _).trans (pair s (f z) (g z) (k ⬝ k))
  exact e.trans ((push (push (k_two _ _) _) _).trans (k_two _ _))

def M (s : Kit r) : Nat → T 1
  | 0 => k
  | j+1 => G s (L s (U r ⬝ k ⬝ W r (M s j) s.e)) (U r) (P s)

theorem oldM (n : Nat) : Known r (M s n) := by
  induction n with
  | zero => exact old_k _
  | succ j ih =>
    exact oldG s (oldL s (known (old_k _) (known ih s.keep))) (old_u _) (oldP s)

theorem mark (n : Nat) (z a : T 1) :
    Conv (M s (n+1) ⬝ z ⬝ a) (M s n ⬝ data s z a) :=
  (push ((triple s _ _ _ _).trans (turn s _ _)) _).trans (triple s _ _ _ _)

theorem peel (n : Nat) (f : T 1 → T 1) :
    Reads r true (fun z => M s n ⬝ f z) f := by
  induction n generalizing f with
  | zero => exact seq (add s (old_k _) _) (same (fun _ => k_two _ _))
  | succ n ih =>
    exact seq (add s (old_k _) _) (seq (same (fun _ => mark s _ _ _))
      (seq (ih (fun z => data s (f z) k)) (left s)))

end FrontierResearch.SingleBinary

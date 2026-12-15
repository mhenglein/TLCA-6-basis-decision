import FrontierResearch.SingleArbitrary1215Gate

/-! The two leading arguments are the first slot. When a bare U
receives y followed by U, it soon reaches y with a nonempty suffix. -/
namespace FrontierResearch.First1215
open SingleArbitrary1215 (chain onStack suffixEmpty Entry passPath walkPath shorten)
open SingleTrace SingleExtract SingleFollow
open TriadRows (Row kr gr hole)
open LastBlock (basis)

variable {c d f : Row} {a b p q t z : Raw} {e r s : List Raw} {i : V 3} {n m : Nat}

def shell (v j l : Row) : Row :=
  .fork (.fork (.fork (.fork (.fork (.fork gr kr) kr) v) j) kr) l

def Shape (c : Row) := ∃ v j l, c = shell v j l

theorem out (h : Shape c) (a t x : Raw) :
    ∃ v b l, Step c (.u ⋄ a ⋄ t ⋄ x) (t ⋄ a ⋄ a ⋄ v ⋄ b ⋄ a ⋄ l) := by
  obtain ⟨v,j,l,rfl⟩ := h
  exact ⟨run a t x v,run a t x j,run a t x l,.u⟩

theorem stopPair (shape : Shape c) (h : Path c z X)
    (pU : Path c p .u) (qU : Path c q .u)
    (v : Path c (stack (p ⋄ z ⋄ q ⋄ a) e) X) : False := by
  obtain ⟨f,j,l,step⟩ := out shape z q a
  obtain ⟨f',j',l',next⟩ := out shape z z f
  have h₀ := onStack pU (z::q::a::e)
  have h₁ := chain h₀ (.more (stack_step step e) (onStack qU (z::z::f::j::z::l::e)))
  obtain ⟨_,u⟩ := count v
  obtain ⟨_,_,w⟩ := shorten h₁ u
  obtain ⟨_,_,atHead⟩ := remove (stack_step next (j::z::l::e)) w
  have empty := suffixEmpty (e := z::z::f'::j'::z::l'::j::z::l::e) h (path atHead)
  contradiction

/-- At or below the minimum, the only possible receiver of a bare input is
K with one further argument, or U with at least two further arguments. -/
theorem receiver (shape : Shape c) (zX : Path c z X)
    (low : ∀ j, j < m → ¬ Entry c j)
    (pass : Pass c p z e [] n) (le : n ≤ m) :
    (Path c p .k ∧ e.length = 1) ∨
    (Path c p .u ∧ ∃ b x r, e = b::x::r) := by
  induction n generalizing p e with
  | zero => cases pass
  | succ n ih =>
    cases pass with
    | step s v =>
      rcases ih v (Nat.le_of_succ_le le) with ⟨t,l⟩|⟨t,l⟩
      · exact .inl ⟨.more s t,l⟩
      · exact .inr ⟨.more s t,l⟩
    | k => exact .inl ⟨.done,rfl⟩
    | u => exact .inr ⟨.done,_,_,_,rfl⟩
    | @one a _ x e _ _ v =>
      have y : Path c (stack (run a z x c) e) X := chain (walkPath v) zX
      obtain ⟨w,j,l,st⟩ := out shape a z x
      rw [SingleSuffix.unique (Step.u (c := c) (a := a) (b := z) (z := x)) st] at y
      have eq := suffixEmpty (e := a::a::w::j::a::l::e) zX y
      contradiction
    | two a => exact (low n le ⟨_,_,_,_,zX,a⟩).elim

/-- The full receiver lemma. In the U case the next argument cannot
itself return bare U, even with an arbitrary remaining suffix. -/
theorem receiverStrong (shape : Shape c) (zX : Path c z X)
    (low : ∀ j, j < m → ¬ Entry c j)
    (pass : Pass c p z e [] n) (le : n ≤ m) :
    (Path c p .k ∧ e.length = 1) ∨
    (Path c p .u ∧ ∃ b x r, e = b::x::r ∧ ¬ Path c b .u) := by
  rcases receiver shape zX low pass le with h | ⟨u,b,x,r,rfl⟩
  · exact .inl h
  refine .inr ⟨u,b,x,r,rfl,?_⟩
  intro bu
  have v := chain (passPath pass) zX
  exact stopPair (a := x) (e := r) shape zX u bu v

theorem oneTest (shape : Shape c) (zX : Path c z X)
    (low : ∀ j, j < m → ¬ Entry c j)
    (pass : Pass c p z (q::e) [] n) (loop : Path c p .u → Path c q .u)
    (le : n ≤ m) : Path c p .k := by
  rcases receiverStrong shape zX low pass le with h | ⟨u,b,x,r,l,stop⟩
  · exact h.1
  cases l
  exact (stop (loop u)).elim

theorem twoTest (shape : Shape c) (zX : Path c z X)
    (low : ∀ j, j < m → ¬ Entry c j)
    (pass : Pass c p z (a::b::e) [] n) (le : n ≤ m) : Path c p .u := by
  rcases receiverStrong shape zX low pass le with ⟨_,l⟩ | h
  · simp at l
  exact h.1

end FrontierResearch.First1215

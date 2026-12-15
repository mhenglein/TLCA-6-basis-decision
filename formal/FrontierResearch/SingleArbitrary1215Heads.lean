import FrontierResearch.SingleArbitrary1215Walk

/-! The second child is t again. When p and q both reach bare U,
the saturated head calls arising from p z q can never return X. -/
namespace FrontierResearch.SingleArbitrary1215
open SingleTrace SingleExtract SingleFollow
open TriadRows (Row kr gr hole)
open LastBlock (basis)

variable {c d f : Row} {a b p q t z : Raw} {e r s : List Raw} {i : V 3} {n m : Nat}

def shell (v j l : Row) : Row :=
  .fork (.fork (.fork (.fork (.fork gr v) gr) j) kr) l

def Shape (c : Row) := ∃ v j l, c = shell v j l

theorem out (h : Shape c) (a t x : Raw) :
    ∃ v b l, Step c (.u ⋄ a ⋄ t ⋄ x) (t ⋄ v ⋄ t ⋄ b ⋄ a ⋄ l) := by
  obtain ⟨v,j,l,rfl⟩ := h
  exact ⟨run a t x v,run a t x j,run a t x l,.u⟩

theorem shorten (v : Path c p q) (h : End c p n) :
    ∃ j, j ≤ n ∧ End c q j := by
  induction v generalizing n with
  | done => exact ⟨_,Nat.le_refl _,h⟩
  | more step _ ih =>
    obtain ⟨_,rfl,s⟩ := remove step h
    obtain ⟨j,le,u⟩ := ih s
    exact ⟨j,Nat.le_succ_of_le le,u⟩

theorem cycle (shape : Shape c) (u : Path c p .u)
    (h : End c (stack (.u ⋄ a ⋄ p ⋄ z) e) n) : False := by
  induction n using Nat.strongRecOn generalizing a z e with
  | ind n ih =>
    obtain ⟨v,b,l,s⟩ := out shape a p z
    obtain ⟨m,rfl,g⟩ := remove (stack_step s e) h
    obtain ⟨j,le,o⟩ := shorten (onStack u (v::p::b::a::l::e)) g
    exact ih j (Nat.lt_succ_of_le le) (a := v) (z := b) (e := a::l::e) o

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
      have eq := suffixEmpty (e := w::z::j::a::l::e) zX y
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
  obtain ⟨_,t⟩ := count (chain (passPath pass) zX)
  obtain ⟨_,_,y⟩ := shorten (onStack u (z::b::x::r)) t
  exact cycle (a := z) (z := x) (e := r) shape bu y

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

end FrontierResearch.SingleArbitrary1215

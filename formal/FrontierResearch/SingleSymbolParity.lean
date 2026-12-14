import FrontierResearch.SingleSymbol

/-! A successful symbolic return already witnesses the odd leaf required by the projection theorem. -/
namespace FrontierResearch.SingleSymbolParity
open SingleRear SingleSymbol

open SingleShape (Block)
open SingleLeaf (chosen)
open LastBlock (basis)
open Val

def bit : Nat → Bool
  | 0 => false
  | n+1 => !(bit n)

/-- When all leaves agree on their depth parity e, the value is constrained at
every depth. In particular, a K holding the marker requires even weight. -/
def Shape (m : Bool) : Bool → Val → Prop
  | _, any => True
  | e, constK => e=m
  | e, mark => e=false
  | e, hold v => Shape m (!e) v ∧ (v=mark → m=false) ∧ v≠hold mark

variable {m e : Bool} {a b : Val} {w : Nat}

theorem wrap (u : e=m) (h : Shape m e a) : Shape m (!e) (hold a) := by
  rw [Shape,Bool.not_not]
  refine ⟨h,?_,?_⟩
  · rintro rfl
    exact u.symm.trans h
  rintro rfl
  have v := h.2.1 rfl
  have p : (!e)=false := h.1
  rw [u,v] at p
  contradiction

theorem erase (h : Shape m e a) : Shape m (!e) (SingleSymbol.drop a) := by
  cases a with
  | any | mark => trivial
  | constK => exact wrap h trivial
  | hold _ => exact h.1

theorem four (h : Shape m e a) : Shape m e (skip 4 a) := by
  have z := erase (erase (erase (erase h)))
  rw [Bool.not_not,Bool.not_not] at z
  exact z

theorem towerShape (n : Nat) (u : e=Bool.xor m (bit n)) : Shape m e (tower n) := by
  induction n generalizing e with
  | zero =>
    change e=m
    rw [u,bit]
    cases m <;> rfl
  | succ n ih =>
    refine ⟨ih ?_,fun v => ?_,fun v => ?_⟩
    · rw [u,bit]
      cases m <;> cases bit n <;> rfl
    · cases n <;> contradiction
    cases n with
    | zero => contradiction
    | succ n =>
      have j : tower n = mark := Val.hold.inj v
      cases n <;> contradiction

theorem fixed (w : Nat) : Shape (bit w) false (tower w) := by
  apply towerShape
  cases bit w <;> rfl

theorem twiceShape (w : Nat) : Shape (bit w) true (diagonal w) := by
  have z := fixed w
  cases w with
  | zero => exact wrap (e := false) rfl z
  | succ _ => exact z.1

theorem onMarker (h : Shape (bit w) false a) :
    Shape (bit w) true (step w mark a) := by
  cases a with
  | any => trivial
  | constK => exact four (wrap h (fixed w))
  | mark => exact four (four (twiceShape w))
  | hold _ => exact four h.1

theorem transfer (h : Shape (bit w) e a) (j : Shape (bit w) e b) :
    Shape (bit w) (!e) (step w a b) := by
  cases a with
  | any => trivial
  | constK => exact wrap h j
  | mark =>
    change e=false at h
    subst e
    exact onMarker j
  | hold _ => exact h.1

theorem uniform (w : Nat) (r : Block) (f : chosen (!e) r = false) :
    Shape (bit w) e (value w r) := by
  induction r generalizing e with
  | leaf =>
    rw [chosen,Bool.not_not] at f
    exact f
  | fork _ _ p q =>
    rw [chosen,Bool.or_eq_false_iff] at f
    have h := transfer (p f.1) (q f.2)
    rw [Bool.not_not] at h
    exact h

theorem aligned (h : Shape m e a) (u : height a = some n) :
    (a=mark ∧ e=false ∧ n=0) ∨ (a=hold mark ∧ e=true ∧ n=1) := by
  induction a generalizing e n with
  | any | constK => contradiction
  | mark =>
    simp only [height,Option.some.injEq] at u
    exact .inl ⟨rfl,h,u.symm⟩
  | hold a ih =>
    cases f : height a with
    | none => rw [height,f] at u; contradiction
    | some i =>
      rcases ih h.1 f with ⟨rfl,g,rfl⟩|⟨j,_⟩
      · simp only [height,Option.map_some,Option.some.injEq] at u
        exact .inr ⟨rfl,by cases e <;> first | rfl | contradiction,u.symm⟩
      exact (h.2.2 j).elim

theorem odd (h : ok r w) : chosen true r := by
  cases f : chosen true r with
  | true => rfl
  | false =>
    have a := uniform (e := false) w r f
    unfold ok at h
    split at h
    · rename_i n g
      rcases aligned a g with ⟨_,_,j⟩|⟨_,j,_⟩ <;> contradiction
    contradiction

theorem complete (h : test r) : Complete (basis (rule r)) := by
  apply (covers h).mpr
  obtain ⟨w,_,v⟩ := List.any_eq_true.mp h
  exact odd v

end FrontierResearch.SingleSymbolParity

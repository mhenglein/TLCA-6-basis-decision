import FrontierResearch.SingleSignalTest

/-! Search seven command positions with an arbitrary inclusive bound on padding.
The equivalence concerns this test alone. -/
namespace FrontierResearch.SingleSignalSearch
open SingleShape (Block)
open SingleSignalCode (Cmd Code)
open SingleSignalEval (Tag combine compute accepts)
open SingleSignalWeight (weight)
open SingleSignalTest (test)

def bounded (n : Nat) : Cmd → Prop
  | .give m _ => m ≤ n
  | .use _ => True

def choices (n : Nat) : List Cmd :=
  .use true :: .use false ::
    (List.range (n+1)).flatMap (fun m => [.give m true,.give m false])

theorem member (n : Nat) (c : Cmd) : c ∈ choices n ↔ bounded n c := by
  cases c with
  | use b => cases b <;> simp [choices,bounded]
  | give m b => cases b <;> simp [choices,bounded,List.mem_range,Nat.lt_succ_iff]

variable {r : Block} {f g : Code} {n i k : Nat}

theorem sameCombine (a : ∀ j, j ≤ 6 → f j = g j) (x y : Tag) :
    combine f x y = combine g x y := by
  cases x with
  | unknown | guard => rfl
  | value i =>
    cases y with
    | value j =>
      rw [combine,combine]
      split
      · rw [a j (by assumption)]
      rfl
    | _ => rfl
  | padded m b => cases m <;> cases b <;> cases y <;> rfl

theorem sameCompute (a : ∀ j, j ≤ 6 → f j = g j) (r : Block) :
    compute f r = compute g r := by
  induction r with
  | leaf => rfl
  | fork _ _ l d => rw [compute,compute,l,d,sameCombine a]

theorem sameAccepts (a : ∀ j, j ≤ 6 → f j = g j) (r : Block) :
    accepts r f = accepts r g := by
  unfold accepts
  rw [sameCompute a]

theorem sameTest (a : ∀ j, j ≤ 6 → f j = g j) (r : Block) :
    test r f = test r g := by
  unfold test
  rw [sameAccepts a]

def put (f : Code) (i : Nat) (c : Cmd) : Code :=
  fun j => if j=i then c else f j

/-- Choose k consecutive entries starting at i. Only the current
prefix is retained as the recursive search tries the next command. -/
def explore (r : Block) (cs : List Cmd) : Nat → Nat → Code → Bool
  | 0, _, f => accepts r f
  | k+1, i, f => cs.any (fun c => explore r cs k (i+1) (put f i c))

theorem found (s : explore r (choices n) k i f) (b : ∀ j, bounded n (f j)) :
    ∃ g : Code, (∀ j, bounded n (g j)) ∧ accepts r g := by
  induction k generalizing i f with
  | zero => exact ⟨f,b,s⟩
  | succ k ih =>
    rw [explore] at s
    obtain ⟨c,u,h⟩ := List.any_eq_true.mp s
    apply ih h
    intro j
    unfold put
    split
    · exact (member n c).mp u
    exact b j

theorem find (b : ∀ j, bounded n (g j)) (s : accepts r g) (endAt : i+k=7)
    (agree : ∀ j, j < i → f j = g j) : explore r (choices n) k i f := by
  induction k generalizing i f with
  | zero =>
    rw [explore,sameAccepts (g:=g) (fun j h => agree j (by omega))]
    exact s
  | succ k ih =>
    rw [explore]
    refine List.any_eq_true.mpr ⟨g i,(member _ _).mpr (b i),ih (by omega) ?_⟩
    intro j h
    unfold put
    split
    · subst j; rfl
    exact agree j (by omega)

/-- Check the weight once before searching. All unused positions
have a fixed admissible command even at the zero bound. -/
def search (r : Block) (n : Nat) : Bool :=
  let h := weight r
  decide (2 ≤ h) && explore r (choices n) 7 0 (fun _ => .use true)

theorem exactSearch (r : Block) (n : Nat) :
    search r n ↔ ∃ f : Code, (∀ i, bounded n (f i)) ∧ SingleSignalTest.test r f := by
  simp only [search,test,Bool.and_eq_true]
  constructor
  · rintro ⟨ok,h⟩
    obtain ⟨f,b,s⟩ := found h (fun _ => trivial)
    exact ⟨f,b,ok,s⟩
  rintro ⟨f,b,ok,h⟩
  exact ⟨ok,find b h rfl (fun j d => (Nat.not_lt_zero j d).elim)⟩

end FrontierResearch.SingleSignalSearch

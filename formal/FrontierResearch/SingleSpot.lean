import FrontierResearch.SingleDeck

/-! Zero-based slot positions and preservation of the last operand. -/
namespace FrontierResearch.SingleSpot
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleDeck

def Hit (l : Terms) (n : Nat) (x : T 1) := ∃ r, l.drop n = x :: r
def Last (l : Terms) (x : T 1) := ∃ r : Terms, l = r ++ [x]

variable {l t : Terms} {n m : Nat} {x y p : T 1}

theorem head (x : T 1) (l : Terms) : Hit (x :: l) 0 x := ⟨_,rfl⟩

theorem limit (a : Hit l n x) : n < l.length := by
  obtain ⟨r,e⟩ := a
  have f := congrArg List.length e
  rw [List.length_drop,List.length_cons] at f
  omega

theorem right (t : Terms) (a : Hit l n x) : Hit (l ++ t) n x := by
  obtain h := limit a
  obtain ⟨r,e⟩ := a
  exact ⟨r ++ t,by rw [List.drop_append_of_le_length (Nat.le_of_lt h),e,List.cons_append]⟩

theorem left (l : Terms) (a : Hit t n x) (e : m = l.length+n) : Hit (l ++ t) m x := by
  unfold Hit
  rw [e,← List.drop_drop,List.drop_left]
  exact a

theorem following (y : T 1) (a : Hit t n x) : Hit (y :: t) (n+1) x := a

theorem cut (a : Hit l n x) {d : Nat} (e : d+m = n) : Hit (l.drop d) m x := by
  unfold Hit
  rw [List.drop_drop,e]
  exact a

theorem constant (x : T 1) (h : n < m) : Hit (copies x m) n x := by
  unfold Hit copies
  rw [List.drop_replicate,show m-n = m-n-1+1 by omega,List.replicate_succ]
  exact ⟨_,rfl⟩

theorem rep (i : Nat) (a : Hit l n x) (g : 1 ≤ i) : Hit (blocks l i) n x := by
  rw [beginBlock l g]
  exact right _ a

theorem repLast (i : Nat) (a : Hit l n x) (g : 1 ≤ i)
    (e : m = (i-1)*l.length+n) : Hit (blocks l i) m x := by
  cases i with
  | zero => contradiction
  | succ i =>
    rw [blocks]
    exact left _ a (by rw [width]; exact e)

theorem measure (a : Last l x) : 1 ≤ l.length := by
  obtain ⟨l,rfl⟩ := a
  simp

theorem keep (l : Terms) (a : Last t x) : Last (l ++ t) x := by
  obtain ⟨r,rfl⟩ := a
  exact ⟨l ++ r,(List.append_assoc _ _ _).symm⟩

theorem keepOne (p : T 1) (a : Last l x) : Last (p :: l) x := keep [p] a

theorem many (x : T 1) (h : 1 ≤ n) : Last (copies x n) x := by
  cases n with
  | zero => contradiction
  | succ => exact ⟨_,SingleList.final _ _⟩

theorem after (a : Last l x) (h : n < l.length) : Last (l.drop n) x := by
  obtain ⟨r,rfl⟩ := a
  rw [List.length_append,List.length_cons,List.length_nil] at h
  exact ⟨_,List.drop_append_of_le_length (by omega)⟩

theorem lastOne (a : Last (p :: l) x) (h : 0 < l.length) : Last l x :=
  after (n := 1) a (by rw [List.length_cons]; omega)

theorem leave (a : Last l x) (h : n+1 = l.length) :
    Conv (app (pad n p) l) (p ⬝ x) := by
  obtain ⟨r,rfl⟩ := a
  rw [List.length_append,List.length_cons,List.length_nil] at h
  exact skip p (s := r) (by omega) [x]

theorem extra (h : n = l.length + m) :
    Conv (app (pad n p) l) (pad m p) := by
  rw [h,SingleLength.pad_add]
  exact erase _ _ rfl

end FrontierResearch.SingleSpot

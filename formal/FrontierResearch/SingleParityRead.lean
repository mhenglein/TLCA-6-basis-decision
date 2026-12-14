import FrontierResearch.SingleDecode

/-! A parity mismatch at any occurrence is enough. The initial
occurrence of the fresh variable lies one edge below its input slot. -/
namespace FrontierResearch.SingleParityRead
open T SingleWire SingleGrade SingleLink SingleCompose3 SingleDecode
open SingleTail (Form row)
open TriadRows (Row)
open SinglePair3 (PairKit)
open SinglePath (aligned)
open SinglePayload (arity enough label)
open SingleFour (size positive)

def phase : V 3 → Bool
  | some none => true
  | _ => false

def env (m : T 1) (i : V 3) (z : T 1) (v : V 3) := m ⬝ label i v z

def value (m : T 1) (i : V 3) (p : Row) (z : T 1) := sub (env m i z) p.term

variable {f : Form}
def payload (s : PairKit f) (m : T 1) (i : V 3) : Row → T 1 → T 1
  | .leaf v, z => label i v z
  | .fork a b, z => data s (payload s m i a z) (value m i b z)

variable {s : PairKit f} {m : T 1} {j : Bool}

theorem encode (w : Marker s N m) (i : V 3) (p : Row) (h : size p ≤ N) :
    ∃ a, Marker s (N-arity p) a ∧ ∀ z, Conv (value m i p z) (a ⬝ payload s m i p z) := by
  induction p with
  | leaf => exact ⟨_,w,fun _ => .refl _⟩
  | fork a b ih _ =>
    rw [size] at h
    have v := enough a
    have y := positive b
    obtain ⟨c,u,e⟩ := ih (by omega)
    rw [show N-arity a = N-arity (.fork a b)+1 by rw [arity]; omega] at u
    cases u with
    | next t _ q => exact ⟨_,t,fun z => (push (e z) (value m i b z)).trans (q _ _)⟩

theorem unpack (w : Marker s N m) (h : size p ≤ N) (a : Stored f j (value m i p)) :
    Stored f (!j) (payload s m i p) := by
  obtain ⟨_,u,v⟩ := encode w i p h
  exact peel u (convert a v)

theorem select (w : Marker s N m) (p : Row) (h : size p ≤ N) (b : aligned j p = false) :
    ∃ i, Stored f (!(phase i ^^ j)) (payload s m i p) → Stored f true id := by
  induction p generalizing j with
  | leaf v =>
    refine ⟨v,fun e => ?_⟩
    match v with
    | none | some none | some (some none) => cases j <;> first | exact e | contradiction
  | fork a c x y =>
    rw [size] at h
    simp only [aligned,Bool.and_eq_false_iff] at b
    have d (i : V 3) : (!(phase i ^^ !j)) = !(!(phase i ^^ j)) := by
      cases phase i <;> cases j <;> rfl
    rcases b with l | r
    · obtain ⟨i,t⟩ := x (by omega) l
      rw [d] at t
      exact ⟨i,fun e => t (left (p := payload s m i a) (q := value m i c) e)⟩
    obtain ⟨i,t⟩ := y (by omega) r
    rw [d] at t
    exact ⟨i,fun e => t (unpack w (by omega)
      (right (p := payload s m i a) (q := value m i c) e))⟩

theorem initial (w : Marker s N m) (i : V 3) : Stored f (phase i) (value m i (row f)) := by
  let b := fun z => U f ⬝ env m i z (some (some none)) ⬝ env m i z (some none) ⬝ env m i z none
  have o := known w
  have v := old_ap o (old_k _)
  refine ⟨b,?_,fun z => ?_⟩
  · unfold b
    match i with
    | none => exact .right (old_ap (old_ap (old_u _) v) v) (.right o .hole)
    | some none => exact .left v (.right (old_ap (old_u _) v) (.right o .hole))
    | some (some none) => exact .left v (.left v (.right (old_u _) (.right o .hole)))
  · let e := env m i z
    have t : cons (e none) (cons (e (some none)) (cons (e (some (some none))) Empty.elim)) = e := by
      funext j
      match j with
      | none | some none | some (some none) => rfl
    have r := Conv.beta (row f).term (e none)
      (cons (e (some none)) (cons (e (some (some none))) Empty.elim))
    rw [t] at r
    exact (push (RankPack.two (row f).term _ _) _).trans r

theorem identity (s : PairKit f) (b : aligned false (row f) = false) : D f 0 := by
  obtain ⟨m,w⟩ := supply s (size (row f))
  obtain ⟨i,t⟩ := select w _ (Nat.le_refl _) b
  rw [Bool.xor_false] at t
  obtain ⟨p,l,e⟩ := t (unpack w (Nat.le_refl _) (initial w i))
  obtain ⟨u,o,a⟩ := SingleBindOdd.abstract_one s.t s.v l
  exact ⟨_,o,fun z => (a z).trans (e z)⟩

end FrontierResearch.SingleParityRead

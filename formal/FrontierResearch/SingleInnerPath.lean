import FrontierResearch.SingleInnerBase

/-! The offset exclusion is a suffix-length comparison at every block. -/
namespace FrontierResearch.SingleInnerPath
open T SingleWire SingleLength SingleList SingleInnerBase
open SingleShape (Block)
open LastBlock (basis)
variable {l f g : List Block} {q : Block} {a b p : T 1} {i j : Nat}
open SinglePath (bound)
open LastBlock (last feed)
open TriadRows (Row kr)

/-- Maximum of right steps minus left steps along a path to a leaf. -/
def delta : Block → Nat
  | .leaf _ => 0
  | .fork a b => max (delta a - 1) (delta b + 1)

def occurs (m : Block → Nat) : List Block → Bool
  | [] => false
  | q::g => decide (g.length+2 ≤ m q) || occurs m g

theorem splitAt {m : Block → Nat} :
    occurs m l ↔ ∃ f q g, l=f++q::g ∧ g.length+2 ≤ m q := by
  induction l with
  | nil =>
    constructor
    · intro h;contradiction
    rintro ⟨f,_,_,h,_⟩
    cases f <;> contradiction
  | cons q g ih =>
    rw [occurs,Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (h|⟨f,q',g',rfl,h⟩)
      · exact ⟨[],q,g,rfl,h⟩
      exact ⟨q::f,q',g',rfl,h⟩
    rintro ⟨f,q',g',e,h⟩
    cases f with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact .inl h
    | cons p f =>
      simp only [List.cons_append,List.cons.injEq] at e
      exact .inr ⟨_,_,_,e.2,h⟩

theorem okBlock (q : Block) (i : Int) (h : (delta q : Int) ≤ i+1) :
    bound i (last q) := by
  induction q generalizing i with
  | leaf => rw [last,bound,decide_eq_true_eq];omega
  | fork a b v w =>
    rw [last,bound,Bool.and_eq_true]
    rw [delta] at h
    exact ⟨v _ (by omega),w _ (by omega)⟩

theorem okList (h : occurs delta l = false) (p : Row)
    (v : bound (1+l.length) p) : bound 1 (feed p l) := by
  induction l generalizing p with
  | nil => exact v
  | cons q l ih =>
    rw [occurs,Bool.or_eq_false_iff] at h
    have e := h.1
    rw [decide_eq_false_iff_not] at e
    apply ih h.2
    rw [bound,Bool.and_eq_true]
    have a := okBlock q (1+(l.length : Int)-1) (by omega)
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,← Int.add_assoc] at v
    exact ⟨v,a⟩

theorem necessary (h : Complete (basis (rule l))) : occurs delta l := by
  cases e : occurs delta l with
  | true => rfl
  | false =>
    apply False.elim
    apply SinglePath.weight _ h
    have j := okList e kr (by rw [bound,decide_eq_true_eq]; omega)
    rw [shape]
    change (true && (bound 1 (feed kr l) && true) && true) = true
    rw [j]
    rfl

end FrontierResearch.SingleInnerPath

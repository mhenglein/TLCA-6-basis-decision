import FrontierResearch.SingleTimeBound

/-! Charge zero at self-application with an active continuation. -/
namespace FrontierResearch.SingleTimeWalk
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleTimeBase

open SingleShadowBase (same equal reserved reserve forbid)
open SingleTimeBound (IH Price skip pairs)

def loose (v : V 3) : Row → List Row → Bool → Int → Bool
  | .leaf i, _, b, j =>
    !(decide (i=v)) || decide (0<j) || (!b && decide (0=j))
  | .fork x y, f, b, j =>
    loose v x f b (j+1) &&
    loose v y (x::f) (b && !same x (.leaf v)) (if skip x y f then j else j-1)

def tight : Row → List Row → Nat → Bool
  | .leaf _, _, _ => true
  | .fork x y, f, j =>
    loose thd (.fork x y) f false j ||
    tight x f (j+1) &&
    if skip x y f then loose thd y (x::f) false j else
      match j with
      | 0 => pairs y && loose thd y (x::f) true 0
      | i+1 => tight y (x::f) i

variable {req : Bool} {D : Int}

theorem gain (h : IH c N) (res : reserved c a b z f)
    (w : Walk c a b z d v e r n) (act : On c (assign a b z v) r m)
    (k : n<N) (ok : loose v d f req D) :
    (e.length : Int) ≤ r.length+D ∧
    ((e.length : Int) = r.length+D → req → ¬headK c (assign a b z v)) := by
  induction d generalizing e n f req D with
  | leaf =>
    cases w
    simp [loose] at ok
    exact ⟨by omega,fun _ g => by simp [g] at ok; exfalso; omega⟩
  | fork x y ih jh =>
    rw [loose,Bool.and_eq_true] at ok
    cases w with
    | left t =>
      obtain ⟨u,v⟩ := ih res t k ok.1
      rw [List.length_cons] at u v
      exact ⟨by omega,fun _ => v (by omega)⟩
    | right p t =>
      have av := along t act
      obtain ⟨u,v'⟩ := jh (reserve res p) t (by omega) ok.2
      have bound := (h p av (by omega)).1.1
      have a' := SingleTimeBound.right h res p av (by omega)
      have aux : req → headK c (assign a b z v) → (req && !same x (.leaf v)) := by
        intro j sel
        cases s : same x (.leaf v) with
        | true => cases equal s;exact (excludes sel p).elim
        | false => rw [j];rfl
      by_cases g : skip x y f
      · rw [if_pos g] at u v'
        have := a' g
        exact ⟨by omega,fun _ r z => v' (by omega) (aux r z) z⟩
      rw [if_neg g] at u v'
      exact ⟨by omega,fun _ r z => v' (by omega) (aux r z) z⟩

theorem time (h : IH c N) (res : reserved c a b z f)
    (w : Walk c a b z d thd e r n) (act : On c z r m)
    (k : n<N) (ok : tight d f i) : Price c (run a b z d) z e r i := by
  induction d generalizing e n f i with
  | leaf =>
    cases w
    exact ⟨⟨by omega,by intro _;exfalso;omega⟩,by intro _;exfalso;omega⟩
  | fork x y ih jh =>
    rw [tight.eq_def] at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with small|ok
    · have u := (gain h res w act k small).1
      exact ⟨⟨by omega,by intro _;exfalso;omega⟩,by intro _;exfalso;omega⟩
    cases w with
    | left t => exact SingleTimeBound.left (ih res t k ok.1)
    | right p t =>
      have av := along t act
      have u := h p av (by omega)
      have g := ok.2
      split at g
      · rename_i eq
        have le := SingleTimeBound.right h res p av (by omega) eq
        have hy := (gain h (reserve res p) t act (by omega) g).1
        exact ⟨⟨by omega,by intro _;exfalso;omega⟩,by intro _;exfalso;omega⟩
      cases i with
      | succ i => exact SingleTimeBound.lift u (jh (reserve res p) t (by omega) g)
      | zero =>
        rw [Bool.and_eq_true] at g
        obtain ⟨h₁,h₂⟩ := gain h (reserve res p) t act (by omega) g.2
        exact SingleTimeBound.bottom u (SingleTimeBound.compare g.1) (by omega)
          (fun _ => h₂ (by omega) rfl)

end FrontierResearch.SingleTimeWalk

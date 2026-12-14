import FrontierResearch.SingleTimeSquare

/-! Two or more terminal perfect trees exclude both orders, independent of all heights. -/
namespace FrontierResearch.SingleTimeLists
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleTimeBase

open SingleShadowBase (same self)
open SingleShadowSquare (square node)
open SingleShadowFirst (earlier earlierFeed)
open SingleTimeWalk (loose tight)
open SingleTimeBound (skip pairs)
open SingleShape (letter Block dot nest feed_append)
open LastBlock (feed last basis)
variable {P Q R : List Block} {D : Int} {req flip : Bool}

open SingleTimeSquare (earlierOK outer perfect)
open SingleTimeTest (test exclude)

def Powers (P : List Block) := ∀ x ∈ P, ∃ n, x=square n

theorem spine (h : Powers P) (pos : 1≤D)
    (v : loose thd d f false (D+P.length)) :
    loose thd (feed d P) f false D := by
  induction P generalizing d with
  | nil => simpa [feed] using v
  | cons q P ih =>
    apply ih (fun x a => h x (.tail q a))
    rw [SingleTimeWalk.loose,Bool.and_eq_true,Bool.false_and]
    obtain ⟨n,rfl⟩ := h q (.head _)
    rw [List.length_cons,Int.natCast_add,Int.natCast_one,← Int.add_assoc] at v
    exact ⟨v,perfect _ _ _ _ (by split <;> omega) (fun _ _ => rfl)⟩

theorem side (h : Powers P) (pos : 1≤D) :
    loose thd (feed (letter flip) P) f false D := by
  apply spine h pos
  cases flip <;> rfl

theorem naked (h : Powers P) (pos : 1≤D) :
    loose thd (feed (letter flip) (P++[dot])) f false D := by
  apply side _ pos
  intro x e
  rcases List.mem_append.mp e with u|u
  · exact h _ u
  exact ⟨0,List.mem_singleton.mp u⟩

def stem (flip : Bool) (P Q R : List Block) :=
  nest flip P (Q++[dot]) R

theorem prefixOK (p : Powers P) (q : Powers Q) (r : Powers R)
    (e : 1≤R.length) (flip : Bool) :
    loose thd (stem flip P Q R) [] false 1 := by
  unfold stem nest
  apply spine r (by decide)
  rw [SingleTimeWalk.loose,Bool.and_eq_true,Bool.false_and]
  exact ⟨side p (by omega),naked q (by split <;> omega)⟩

theorem check (p : Powers P) (q : Powers Q) (r : Powers R)
    (e : 1≤R.length) (flip : Bool) (n : Nat) :
    test (nest flip P (Q++[dot]) (R++[square (n+1)])) := by
  have old : earlier 0 (nest flip P (Q++[dot]) (R++[square (n+1)])) := by
    unfold nest
    cases flip <;> simp [earlierFeed,letter,earlier,kr,gr] <;> constructor <;> omega
  rw [test,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨earlierOK old (.inl rfl) _ (by decide),earlierOK old (.inr rfl) _ (by decide)⟩,?_⟩
  unfold nest
  rw [feed_append _ R]
  exact outer (prefixOK p q r e flip) n

theorem negative (p : Powers P) (q : Powers Q) (r : Powers R)
    (e : 2≤R.length) (flip : Bool) :
    ¬ Complete (basis (nest flip P (Q++[dot]) R)) := by
  obtain ⟨g,x,eq⟩ := (List.eq_nil_or_concat R).resolve_left
    (by intro h;rw [h] at e;contradiction)
  rw [List.concat_eq_append] at eq
  subst R
  have prev : Powers g := fun x h => r x (List.mem_append_left _ h)
  obtain ⟨n,rfl⟩ := r x (by simp)
  rw [List.length_append,List.length_singleton] at e
  cases n with
  | zero => exact SingleShadowLists.negative p q prev (.inr (by omega))
  | succ n => exact exclude (check p q prev (by omega) flip n)

end FrontierResearch.SingleTimeLists

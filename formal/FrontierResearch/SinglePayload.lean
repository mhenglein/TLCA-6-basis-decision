import FrontierResearch.SingleMarker

/-! A tree with the same marker at each leaf. Read an internal node
as the pair of its left payload and its entire right interpretation. -/
namespace FrontierResearch.SinglePayload
open T SingleWire SingleMarker
open TriadRows (Row)
open SingleFour (size positive)

def focus : V 3 → V 3 → Bool
  | none, none | some none, some none
  | some (some none), some (some none) => true
  | _, _ => false

def hits (i : V 3) : Row → Nat
  | .leaf v => if focus i v then 1 else 0
  | .fork a b => hits i a + hits i b

def repeated (c : Row) := ∃ i, 2 ≤ hits i c

def arity : Row → Nat
  | .leaf _ => 0
  | .fork a _ => arity a + 1

theorem enough (t : Row) : arity t ≤ size t := by
  induction t with
  | leaf => exact Nat.zero_le _
  | fork _ b ih _ => exact Nat.add_le_add ih (positive b)

variable {n : Nat} {c : Row} (s : Kit c n) (p : Pair c n)
  (i : V 3) (m : Nat) (z : T (n+1))

def label (i v : V 3) (z : T (n+1)) := if focus i v then z else k

def env (v : V 3) := mark s p m ⬝ label i v z

def value (t : Row) := sub (env s p i m z) t.term

def data : Row → T (n+1)
  | .leaf v => label i v z
  | .fork a b => p.p ⬝ data a ⬝ value s p i m z b

theorem unpack (t : Row) (h : size t ≤ m) :
    Conv (value s p i m z t) (mark s p (m - arity t) ⬝ data s p i m z t) := by
  induction t with
  | leaf => exact .refl _
  | fork a b ih _ =>
    rw [size] at h
    have v := enough a
    have w := positive b
    have e : m - arity a = m - arity (.fork a b) + 1 := by rw [arity]; omega
    have q := ih (by omega)
    rw [e] at q
    exact (Conv.ap q (.refl _)).trans (mark_step _ _ _ _ _)

theorem inputs (s : Kit c n) (p : Pair c n) (i : V 3) (m : Nat) :
    Context c (fun x => u c ⬝ env s p i m x (some (some none)) ⬝
      env s p i m x (some none) ⬝ env s p i m x none) := by
  have e := mark_old s p m
  have q := old_ap e (old_k c)
  match i with
  | none => exact .left (old_ap (old_ap (old_u c) q) q) (.left e .hole)
  | some none => exact .right q (.left (old_ap (old_u c) q) (.left e .hole))
  | some (some none) => exact .right q (.right q (.left (old_u c) (.left e .hole)))

theorem run : Conv (u c ⬝ env s p i m z (some (some none)) ⬝
    env s p i m z (some none) ⬝ env s p i m z none) (value s p i m z c) := by
  let e := env s p i m z
  have t : cons (e none) (cons (e (some none)) (cons (e (some (some none))) Empty.elim)) = e := by
    funext v
    match v with
    | none | some none | some (some none) => rfl
  have q := Conv.beta c.term (e none)
    (cons (e (some none)) (cons (e (some (some none))) Empty.elim))
  rw [t] at q
  exact (Conv.ap (RankPack.two c.term _ _) (.refl _)).trans q

end FrontierResearch.SinglePayload

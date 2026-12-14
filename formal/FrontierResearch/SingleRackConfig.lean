import FrontierResearch.SingleRackPrescribe
import FrontierResearch.SingleAdjacent

/-! Parameters for both endings when the trailing count is at least two. List indices start at zero. -/
namespace FrontierResearch.SingleRackConfig
open T SingleWire SingleList SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
open SingleWordList (Good B slots len emit sizeE)
open SingleOneLoad (C)
open SingleOneGain (Data)
variable {s : Spec} {a x y f p z : T 1} {l t : Terms}

open SingleSpot (Hit)
open SingleSeries (old_pad)
open SingleLine (Valid)
open SingleBalance (Balanced)

structure Config (s : Spec) where
  v : Data s
  two : 2 ≤ R s
  u : Nat
  h : Nat
  n : Nat
  lo : 2*M s+6 ≤ u
  room : u ≤ h
  big : h+B s ≤ n

variable {d : Config s}

def skipN (d : Config s) := d.n+d.u-2
def Q (d : Config s) : T 1 := pad (skipN d+2*M s-2) k
def c (d : Config s) := U s ⬝ Q d
def width (d : Config s) := J s*d.n+D s+B s
def zero (d : Config s) : T 1 := pad (width d+M s-4) (U s)
def atU (d : Config s) : T 1 := pad (2*d.n-1-skipN d-2+(R s-2)) (U s)
def alpha (d : Config s) : T 1 := pad (width d+M s-2-skipN d-3) (U s)
def output (d : Config s) (i : Nat) : T 1 := pad (d.n+M s-3+i) (U s)
def late (d : Config s) : T 1 := pad (d.h+d.n+2*M s-2-skipN d-3) (U s)

theorem M3 (d : Config s) : 3 ≤ M s := by
  have := d.two
  have := d.v.one
  unfold M R at *
  omega

theorem high (d : Config s) : 2*d.n+B s ≤ width d := by
  obtain ⟨j,_⟩ := SingleOneTail.count d.v.hasD d.v.route
  have := Nat.mul_le_mul_right d.n j
  unfold width J
  omega

theorem goodC (d : Config s) : Good s (c d) :=
  old_ap (old_u _) (old_pad _ (old_k _))

structure Marks (d : Config s) (t : Terms) (third : T 1 := zero d) : Prop where
  size : t.length=d.n
  start : ∃ r, t = c d :: c d :: third :: r
  early : Hit t (d.u-M s-1) (alpha d)
  next : Hit t (d.u-M s) (alpha d)
  pick : Hit t (d.u-1) (atU d)

theorem marked {r : Terms} {third : T 1} (h : t=l++r) (e : t.length=d.n)
    (b : ∃ v, l = c d :: c d :: third :: v)
    (p : Hit l (d.u-M s-1) (alpha d))
    (q : Hit l (d.u-M s) (alpha d))
    (z : Hit l (d.u-1) (atU d)) : Marks d t third := by
  subst t
  refine ⟨e,?_,SingleSpot.right _ p,SingleSpot.right _ q,SingleSpot.right _ z⟩
  obtain ⟨v,rfl⟩ := b
  exact ⟨_,rfl⟩

theorem program (s : Spec) (n : Nat) (p : Nat → T 1) (o : ∀ i, Good s (p i)) :
    ∃ l : Terms, l.length=n ∧ Valid (row s) l ∧ ∀ i, i<n → Hit l i (p i) := by
  induction n generalizing p with
  | zero => exact ⟨[],rfl,(fun _ h => by cases h),fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    obtain ⟨l,e,v,q⟩ := ih (fun i => p (i+1)) (fun i => o _)
    refine ⟨p 0 :: l,by rw [List.length_cons,e],?_,?_⟩
    · intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact o 0
      exact v x h
    intro i b
    cases i with
    | zero => exact SingleSpot.head _ _
    | succ i => exact SingleSpot.following _ (q _ (Nat.lt_of_succ_lt_succ b))

theorem firstThree (h : Hit l 0 x) (b : Hit l 1 y) (u : Hit l 2 z) :
    ∃ t, l = x :: y :: z :: t := by
  obtain ⟨_,e⟩ := h
  rw [List.drop_zero] at e
  subst l
  obtain ⟨_,e⟩ := b
  rw [List.drop_succ_cons,List.drop_zero] at e
  subst_vars
  obtain ⟨t,e⟩ := u
  rw [List.drop_succ_cons,List.drop_succ_cons,List.drop_zero] at e
  exact ⟨t,by rw [e]⟩

theorem oneLeft {w : Word} (h : Balanced w i) (t : lefts w=1) :
    w = .start ∨ w = .D .start := by
  induction h with
  | start => exact .inl rfl
  | @L w i _ _ => have := positive w;rw [lefts] at t;omega
  | @D w i b ih =>
    rcases ih t with rfl|rfl
    · exact .inr rfl
    cases b with | D h => cases h

theorem twoLists {w : Word} (b : Balanced w i) (j : 2 ≤ lefts w) (f : T 1) (l : Terms) :
    ∃ t, emit f l w = l ++ l ++ t ∨ emit f l w = (l ++ [f]) ++ l ++ t := by
  induction b with
  | start => contradiction
  | @L w i h ih =>
    by_cases a : 2 ≤ lefts w
    · obtain ⟨t,u⟩ := ih a
      refine ⟨t++l,?_⟩
      rw [emit]
      rcases u with q|q
      · exact .inl (by rw [q,List.append_assoc (as := l++l)])
      · exact .inr (by rw [q,List.append_assoc (as := (l++[f])++l)])
    rcases oneLeft h (by have := positive w;omega) with rfl|rfl
    · exact ⟨[],.inl (List.append_nil _).symm⟩
    · exact ⟨[],.inr (List.append_nil _).symm⟩
  | @D w i h ih =>
    obtain ⟨t,u⟩ := ih j
    refine ⟨t++[f],?_⟩
    rw [emit]
    rcases u with q|q
    · exact .inl (by rw [q,List.append_assoc (as := l++l)])
    · exact .inr (by rw [q,List.append_assoc (as := (l++[f])++l)])

end FrontierResearch.SingleRackConfig

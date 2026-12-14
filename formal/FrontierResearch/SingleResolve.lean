import FrontierResearch.SingleReturn

/-! Use the first or second supplied operand, allowing any number of later operands. The condition on the middle expression is tested only when it has a successful trace. -/
namespace FrontierResearch.SingleResolve
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleSeen (Seen Shows)
open SingleReturn
open SingleNetwork (unmarked join)
open LastBlock (basis)

structure Frame where
  c : Row
  before : Raw → List Raw
  after : Raw → List Raw
  first : Raw → Raw
  middle : Raw → Raw → Raw
  leading : ∀ {a}, old a → Every old (before a)
  firstOld : ∀ {a}, old a → old (first a)
  trailing : ∀ {a}, old a → Every old (after a)
  heads : ∀ a z, ∃ l k r, before a ++ middle a z :: first a :: after a =
    stack a l :: stack a k :: r
  move : ∀ a b z, Step c (.u ⋄ a ⋄ b ⋄ z)
    (stack (stack b (before a) ⋄ middle a z ⋄ first a) (after a))

def supply (s : Frame) (a z : Raw) :=
  s.before a ++ s.middle a z :: s.first a :: s.after a

theorem action (s : Frame) (a b z : Raw) :
    Step s.c (.u ⋄ a ⋄ b ⋄ z) (stack b (supply s a z)) := by
  rw [supply,stack_append]
  exact s.move _ _ _

theorem returnsOne (s : Frame) (a : Raw) : Returns s.c (.u ⋄ a) :=
  fun _ => SingleReturn.next (fun _ => before (.more (action s _ _ _) .done)
    (given (refl _ _) _))

def Shorter (c : Row) (n : Nat) :=
  ∀ p, old p → Shows c (p ⋄ X) n → Kind c p

def Middle (s : Frame) := ∀ a, old a → ∀ {n},
  Shows s.c (s.middle a X) n → Shorter s.c n →
    Kind s.c (s.first a) ∧ ∀ z, To s.c (s.middle a z) z

theorem relay (s : Frame) (a b z : Raw) (v : Kind s.c a) :
    To s.c (stack a (supply s b z)) b := by
  obtain ⟨l,k,r,e⟩ := s.heads b z
  unfold supply
  rw [e,stack,stack]
  rcases v with g | g
  · exact given (arg (after (g _) (given (refl _ _) _)) _) _
  · refine before (SingleYield.lift (SingleYield.ap (SingleYield.ap g _) _) _) ?_
    refine given (SingleReturn.next (fun y => before
      (.more (action s _ _ y) .done) ?_)) r
    exact given (given (refl _ _) _) _

theorem receive (s : Frame) (a b z : Raw) (g : Kind s.c a) (h : Kind s.c b) :
    To s.c (b ⋄ z ⋄ a) z := by
  rcases h with u | u
  · exact arg (u _) _
  · refine before (SingleYield.ap (SingleYield.ap u _) _) ?_
    exact SingleReturn.next (fun x => before (.more (action s z a x) .done)
      (relay s a z x g))

theorem transfer (s : Frame) (a b : Raw) (g : Kind s.c (s.first a))
    (h : Kind s.c (stack b (s.before a))) (u : ∀ z, To s.c (s.middle a z) z) :
    Returns s.c (.u ⋄ a ⋄ b) :=
  fun z => before (.more (s.move a b z) .done)
    (given (after (receive s _ _ _ g h) (u z)) _)

theorem visible (s : Frame) (e : Middle s) (p : Raw) (l : List Raw)
    (a : old p) (u : Every old l) (v : Seen s.c (stack (p ⋄ X) l) n) : Kind s.c p := by
  induction n using Nat.strongRecOn generalizing p l with
  | ind n ih =>
    rcases classify s.c p with ⟨_,_,g⟩ | ⟨_,g⟩ | tag
    · obtain ⟨_,t⟩ := SingleSeen.neutralStack (.arg g) l
      exact (SingleSeen.not_old a (SingleSeen.stackHead (p ⋄ X) l (SingleSeen.neutral t v))).elim
    · obtain ⟨i,rfl,b⟩ := SingleSeen.remove (stack_step (.left g) l) v
      exact back g (ih i (Nat.lt_succ_self _) _ l (step_old g a) u b)
    cases tag with
    | k => exact .inl (returnsK _)
    | k1 =>
      obtain ⟨_,_,h⟩ := SingleSeen.remove (stack_step .k l) v
      exact (SingleSeen.unmarked a.2 u h).elim
    | u => exact .inr .done
    | u1 => exact .inl (returnsOne _ _)
    | @u2 p q =>
      obtain ⟨i,rfl,h⟩ := SingleSeen.remove (stack_step (s.move p q X) l) v
      rw [← stack_append] at h
      have hp : old p := a.1.2
      have ho := unmarked a.2 (s.leading hp)
      have hu := push (s.firstOld hp) (join (s.trailing hp) u)
      have w : Seen s.c (stack (stack q (s.before p) ⋄ s.middle p X)
          (s.first p :: (s.after p ++ l))) i := h
      obtain ⟨m,d,g⟩ := SingleFreeze.shorter w ho hu
      have outer := ih m (by omega) _ _ ho hu g
      have mid := SingleSeen.extract w (apply_old (.ap (.plain ho) .source) hu)
      have hyp : ∀ x, old x → Shows s.c (x ⋄ X) i → Kind s.c x := by
        rintro x hx ⟨r,j,b,c,f⟩
        exact ih j (by omega) _ r hx b f
      obtain ⟨first,body⟩ := e p hp mid hyp
      exact .inl (transfer s p q first outer body)

theorem denied (s : Frame) (e : Middle s) : ¬ Represents (basis s.c) turn := by
  intro h
  obtain ⟨p,hp,v,q,m⟩ := target h
  obtain ⟨n,g⟩ := count v
  have o : old F := fun t => nomatch t
  rcases visible s e p [.k,F] hp (push trivial (push o (nil _))) (SingleSeen.bare g) with r | r
  · exact cannot r m
  · exact noU r m

theorem blocked (s : Frame) (e : Middle s) : ¬ Complete (basis s.c) :=
  fun h => denied s e (h _)

end FrontierResearch.SingleResolve

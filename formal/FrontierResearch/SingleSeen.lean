import FrontierResearch.SingleVisible

/-! Reaching the marked head suffices for extraction. Residual arguments may include active copies of the same source. -/
namespace FrontierResearch.SingleSeen
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

inductive Seen (c : Row) : Raw → Nat → Prop
  | done {p} : startsX p → Seen c p 0
  | more {p q n} : Step c p q → Seen c q n → Seen c p (n+1)

def Shows (c : Row) (q : Raw) (n : Nat) :=
  ∃ l i, Every old l ∧ i ≤ n ∧ Seen c (stack q l) i

theorem bare (t : End c p n) : Seen c p n := by
  induction t with
  | done => exact .done rfl
  | more m _ ih => exact .more m ih

theorem remove (m : Step c p q) (s : Seen c p n) : ∃ i, n = i+1 ∧ Seen c q i := by
  cases s with
  | done h => exact (stuck m h).elim
  | more t u =>
    cases SingleSuffix.unique t m
    exact ⟨_,rfl,u⟩

theorem split (s : Split p a b) (t : startsX p) : startsX a ∨ startsX b := by
  induction s with
  | left => exact .inl rfl
  | right => exact .inr rfl
  | other | k | u => contradiction
  | ap _ _ ih _ => exact ih t

theorem split_seen (e : Seen c p n) (s : Split p a b) : Seen c a n ∨ Seen c b n := by
  induction e generalizing a b with
  | done t => exact (split s t).imp Seen.done Seen.done
  | more m _ ih =>
    obtain ⟨_,_,i,j,t⟩ := SingleExtract.simulate m s
    exact (ih t).imp (.more i) (.more j)

theorem widen (h : Shows c q n) (e : n ≤ j) : Shows c q j := by
  obtain ⟨l,i,v,b,m⟩ := h
  exact ⟨l,i,v,Nat.le_trans b e,m⟩

theorem not_old (v : old p) (s : startsX p) : False := by
  induction p with
  | k | u => exact s
  | name => exact v s
  | ap _ _ ih _ => exact ih v.1 s

theorem unopened (a : Ready q p) (s : startsX p) : False := by
  induction a with
  | plain v => exact not_old v s
  | ap _ _ ih => exact ih s

theorem stackHead (p : Raw) (l : List Raw) (s : startsX (stack p l)) : startsX p := by
  induction l generalizing p with
  | nil => exact s
  | cons x _ ih => exact ih (p ⋄ x) s

theorem extract (e : Seen c p n) (h : Store q p) : Shows c q n := by
  induction n generalizing p with
  | zero =>
    cases e with
    | done t =>
      rcases unroll h with a | ⟨l,rfl,_⟩
      · exact (unopened a t).elim
      · exact ⟨[],0,nil _,Nat.le_refl _,.done (stackHead q l t)⟩
  | succ n ih =>
    have take {p} (s : Seen c p (n+1)) (h : Ready q p) : Shows c q (n+1) := by
      cases s with
      | more m v => exact widen (ih v (keep m h)) (Nat.le_succ _)
    rcases unroll h with v | ⟨l,rfl,w⟩
    · exact take e v
    rcases split_seen e (split_stack (choose q).1 l) with v | v
    · refine ⟨_,_,?_,Nat.le_refl _,v⟩
      intro t ht
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      exact erased _
    · exact take v (ready (erased q) w)

theorem blocked (h : Partial p) (s : Seen c p n) : False := by
  cases s with
  | done t => cases h <;> contradiction
  | more m _ =>
    cases h with
    | k | u => cases m
    | k1 | u1 => cases m with | left e => cases e
    | u2 => cases m with | left e => cases e with | left e => cases e

theorem neutral (h : Neutral i p j) (s : Seen c p n) : startsX p := by
  cases s with
  | done t => exact t
  | more m _ => exact (SingleProbe.neutral_stuck h m).elim

theorem neutralStack (h : Neutral i p j) (l : List Raw) :
    ∃ k, Neutral i (stack p l) k := by
  induction l generalizing p j with
  | nil => exact ⟨_,h⟩
  | cons _ _ ih => exact ih (.arg h)

theorem unmarked (h : old p) (v : Every old l) (s : Seen c (stack p l) n) : False := by
  have u : old (stack p l) := by
    clear s
    induction l generalizing p with
    | nil => exact h
    | cons _ _ ih => exact ih ⟨h,(pop v).1⟩ (pop v).2
  clear h v
  generalize stack p l = t at s u
  induction s with
  | done t => exact not_old u t
  | more m _ ih => exact ih (step_old m u)

end FrontierResearch.SingleSeen

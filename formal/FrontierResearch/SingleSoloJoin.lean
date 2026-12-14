import FrontierResearch.SingleSoloLayer

/-! Compose gain-one certificates through a dead operator. -/
namespace FrontierResearch.SingleSoloJoin
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open SingleShadowSquare (node square)
open TriadRows (gr kr hole)
open SingleSoloForm

open SingleSoloLayer

inductive Good (H : Nat) (t : Raw) : Raw → List Raw → List Raw → Nat → Prop
  | step {p q e r n} : Step (rule H) p q → Good H t q e r n → Good H t p e r (n+1)
  | k {y e} : Good H t (.k ⋄ t) (y :: e) e 1
  | u {y z e r n} : Pass (rule H) y (t ⋄ z) (R H z :: e) r n →
      r.length = e.length → Good H t (.u ⋄ t) (y :: z :: e) (z :: r) (n+1)
  | pair {a b y e s r n m} :
      Pass (rule H) b (a ⋄ y) (R H y :: e) s n → s.length = e.length →
      Good H t a (y :: s) r m → Good H t (.u ⋄ a ⋄ b) (y :: e) r (n+m+1)

variable {H h n i j k m : Nat} {a b p q t x y z : Raw} {e s r : List Raw}

theorem size (v : Good H t p e r n) : e.length = r.length+1 := by
  induction v with
  | step _ _ ih => exact ih
  | k => rfl
  | u _ a => simp only [List.length_cons,a]
  | pair _ a _ ih =>
    simp only [List.length_cons] at *
    omega

theorem through (v : Good H t p e r n) (h : On (rule H) t r j) :
    On (rule H) p e (n+j) ∧ Layer H p := by
  induction v with
  | step m _ ih =>
    obtain ⟨a,b⟩ := ih h
    rw [Nat.add_right_comm]
    exact ⟨SingleFollow.push m a,.step m b⟩
  | @k y e =>
    have a := Active.right (.k (y := y)) h
    exact ⟨a,.k ⟨_,_,a⟩⟩
  | u u _ =>
    have a := Active.right (first u) h
    exact ⟨a,.u ⟨_,_,a⟩⟩
  | pair v _ _ ih =>
    obtain ⟨a,b⟩ := ih h
    have w := Active.left (Active.right (first v) a)
    rw [Nat.add_right_comm,Nat.add_assoc _ _ j,← Nat.add_right_comm _ 1]
    exact ⟨w,.pair ⟨_,_,w⟩ b⟩

def Equal (H : Nat) (p t : Raw) (e r : List Raw) (n : Nat) :=
  (¬ Live (rule H) p ∧ Good H t (p ⋄ t) e r n) ∨ (¬ Layer H t ∧ Later (rule H) (p ⋄ t) (t ⋄ t))

theorem weak (a : Equal H p t e r n) : After (rule H) (p ⋄ t) t := by
  rcases a with ⟨d,_⟩ | ⟨_,w⟩
  · exact both (any d) refl
  exact SingleTimeBase.trans (weaken w) (both refl refl)

theorem use (a : Equal H p t e r n) (v : Layer H t) : ¬ Live (rule H) p ∧ Good H t (p ⋄ t) e r n :=
  a.resolve_right (fun h => h.1 v)

def Basic (H : Nat) (n : Nat) :=
  ∀ {p t e r i j}, i < n → Pass (rule H) p t e r i → On (rule H) t r j →
    e.length ≤ r.length+1 ∧ (e.length = r.length+1 → Equal H p t e r i)

def Strict (H : Nat) (n : Nat) :=
  ∀ {p t e r i j}, i < n → Pass (rule H) p t e r i → On (rule H) t r j →
    Layer H p → Layer H t → r.length ≤ e.length → Later (rule H) (p ⋄ t) (t ⋄ t)

def Join (H : Nat) (n : Nat) :=
  ∀ {p q t y e s r i j k}, i+j < n → Good H q p (y :: e) s i →
    Good H t q s r j → On (rule H) t r k → Good H t (p ⋄ y) e r (i+j)

theorem join {s : List Raw} {k : Nat} (b : Basic H n) (ih : Join H n) (le : i+j ≤ n)
    (v : Good H q p (y :: e) s i) (w : Good H t q s r j) (a : On (rule H) t r k) :
    Good H t (p ⋄ y) e r (i+j) := by
  cases v with
  | step u g =>
    rw [Nat.add_right_comm]
    exact .step (.left u) (ih (by omega) g w a)
  | k => rw [Nat.add_comm]; exact .step .k w
  | u f z =>
    rw [Nat.add_right_comm]
    exact .pair f z w
  | @pair l d _ _ st _ m i f z g =>
    have g' : Good H t (l ⋄ y) st r (i+j) := ih (by omega) g w a
    have u := through g' a
    have x := (b (by omega) f u.1).2
    have t := use (x (by simp only [List.length_cons,z])) u.2
    rw [Nat.add_right_comm,Nat.add_assoc m]
    exact .step fire (ih (by omega) t.2 g' a)

theorem self (b : Basic H n) (h : i < n) (v : Pass (rule H) t t e r i) (a : On (rule H) t r j) :
    e.length ≤ r.length := by
  obtain ⟨p,q⟩ := b h v a
  by_cases z : e.length = r.length+1
  · have w : Live (rule H) t := ⟨_,_,a⟩
    rcases q z with ⟨d,_⟩ | ⟨_,u⟩
    · exact (d w).elim
    exact (no_loop u ⟨_,_,.right v a⟩).elim
  omega

theorem strict_self (s : Strict H n) (h : i < n) (v : Pass (rule H) t t e r i)
    (a : On (rule H) t r j) (l : Layer H t) : e.length < r.length := by
  apply Nat.lt_of_not_ge
  intro w
  exact no_loop (s h v a l l w) ⟨_,_,.right v a⟩

end FrontierResearch.SingleSoloJoin

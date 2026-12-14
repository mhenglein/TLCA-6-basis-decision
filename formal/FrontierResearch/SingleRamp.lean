import FrontierResearch.SingleLift
import FrontierResearch.SingleDeck

/-! A reset selector descends by two slots until either copy of a. The first selects p and the second selects b. -/
namespace FrontierResearch.SingleRamp
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleDeck SingleLift

def wide (s : Counts) := s.J * base s
def endSize (s : Counts) := total s + s.R - wide s - M s - 4
def deep (s : Counts) := h s + total s + 2*s.R - 4

def P (s : Counts) := pad (deep s) (U s 0)
def c (s : Counts) := pad (s.R+1) (U s 0 ⬝ P s)
def a (s : Counts) := pad (s.R+1+(wide s-3)) (k (n := 1))
def p (s : Counts) := pad (endSize s) (U s 0)
def b (s : Counts) := pad (endSize s-1) (U s 0)
def prog (s : Counts) := L s (c s) (a s) (p s) (b s)
def dataList (s : Counts) := layout s (c s) (a s) (p s) (b s)

def G (s : Counts) (f : T 1) := U s 0 ⬝ f ⬝ f

theorem bound (s : Counts) : 6 ≤ base s ∧ base s ≤ wide s ∧ wide s + M s + 6 ≤ h s ∧
    h s + 2*s.R ≤ N s ∧ 2*N s ≤ total s := by
  have t := s.two
  have j := s.one
  have m : s.R ≤ M s := product s
  have w : base s ≤ wide s := by
    have e := Nat.mul_le_mul_right (base s) j
    rwa [Nat.one_mul] at e
  have v : base s = M s + (s.R+s.R) := rfl
  have e : h s = wide s + base s + s.R := by rw [h,Nat.succ_mul]; rfl
  have r : h s ≤ s.J*s.J*h s := by
    have u := Nat.mul_le_mul_right (h s) (Nat.mul_le_mul j j)
    rwa [Nat.one_mul] at u
  have u : 2*N s ≤ total s := Nat.mul_le_mul_right (N s) (Nat.succ_le_succ j)
  have vN : N s = s.J*s.J*h s + (s.R+M s) := rfl
  exact ⟨by omega,w,by omega,by omega,u⟩

theorem space (s : Counts) : 1 ≤ endSize s := by
  have := bound s
  unfold endSize
  omega

theorem built (s : Counts) : Known s 0 (prog s) :=
  SingleMany.old_call
    (known s (SingleSeries.old_pad _ (old_ap (old_u _) (SingleSeries.old_pad _ (old_u _))))
      (SingleSeries.old_pad _ (old_k _)))
    (known s (SingleSeries.old_pad _ (old_u _)) (SingleSeries.old_pad _ (old_u _)))

theorem writes (s : Counts) : Writes (prog s) (dataList s) := full _ _ _ _ _
theorem span (s : Counts) : (dataList s).length = h s := SingleLift.span _ _ _ _ _

def tail (s : Counts) (f : T 1) (e z : Terms) :=
  a s :: a s :: (e ++ p s :: b s :: (z ++ [f,f]))

theorem pick (s : Counts) (q y : T 1) (e t : Terms)
    (he : e.length + (s.R+1) = s.R+1+(wide s-3)) :
    Conv (app (U s 0 ⬝ q) (a s :: y :: (e ++ t))) (app k t) := by
  refine (hop s q _ y _).trans ?_
  have u : ((iter q y s.J :: copies q s.R) ++ e).length = s.R+1+(wide s-3) := by
    rw [List.length_append,List.length_cons,size,Nat.add_comm]
    exact he
  have v := skip k u t
  rw [List.append_assoc] at v
  exact v

theorem near (s : Counts) (q f : T 1) (e z : Terms)
    (he : e.length = wide s-3) (hz : z.length = endSize s) :
    Conv (app (U s 0 ⬝ q) (tail s f e z)) (G s f) := by
  refine (pick s q (a s) e _ (by omega)).trans ?_
  exact (lift (k_two (p s) (b s)) _).trans (pairEnd f hz)

theorem far (s : Counts) (q f : T 1) (e z : Terms)
    (he : e.length = wide s-3) (hz : z.length = endSize s) :
    Conv (app (U s 0 ⬝ q) ((tail s f e z).drop 1)) (G s f) := by
  have := bound s
  have v := space s
  obtain ⟨x,e,rfl⟩ := nonempty (l := e) (by omega)
  obtain ⟨y,z,rfl⟩ := nonempty (l := z) (by omega)
  rw [List.length_cons] at he hz
  have u := pick s q x (e ++ [p s]) (b s :: y :: (z ++ [f,f])) (by simp; omega)
  rw [List.append_assoc] at u
  refine u.trans ?_
  exact (lift (k_two (b s) y) _).trans (pairEnd (p := U s 0) (l := z) (d := endSize s-1) f (by omega))

theorem run (s : Counts) (f : T 1) (e z : Terms)
    (he : e.length = wide s-3) (hz : z.length = endSize s) (n : Nat) (q : T 1) :
    Conv (app (U s 0 ⬝ q) (copies (c s) n ++ tail s f e z)) (G s f) := by
  match n with
  | 0 => exact near s q f e z he hz
  | 1 =>
    exact (peel s q (a s) (U s 0 ⬝ P s) _).trans (far s (P s) f e z he hz)
  | n+2 =>
    rw [SingleList.first,SingleList.first]
    exact (peel s q (c s) (U s 0 ⬝ P s) _).trans (run s f e z he hz n (P s))

def Win (s : Counts) (f : T 1) (t : Terms) :=
  ∀ (i : Nat), i ≤ M s+1 → ∀ q, Conv (app (U s 0 ⬝ q) (t.drop i)) (G s f)

theorem win (s : Counts) (f : T 1) (e z : Terms)
    (he : e.length = wide s-3) (hz : z.length = endSize s) :
    Win s f (copies (c s) (M s) ++ tail s f e z) := by
  intro i hi q
  by_cases t : i ≤ M s
  · rw [List.drop_append_of_le_length (by rw [size]; exact t)]
    unfold copies
    rw [List.drop_replicate]
    exact run s f e z he hz _ _
  · rw [show i = (copies (c s) (M s)).length+1 by rw [size]; omega,← List.drop_drop]
    rw [List.drop_left]
    exact far _ _ _ _ _ he hz

end FrontierResearch.SingleRamp

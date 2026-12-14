import FrontierResearch.SingleStrip

/-! Use the final run of Z’s. The index of select is the number of nonfinal steps. -/
namespace FrontierResearch.SingleExit
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleLift SingleRamp SingleSchedule SingleDeck SingleStrip SingleLength

def depth (s : Counts) := 2*s.J-2
def budget (s : Counts) := M s + 3*s.R + depth s * (s.R-2)
def inlet (s : Counts) := total s - M s - 1
def C (s : Counts) := pad (inlet s) (U s 0 ⬝ (k ⬝ select s k (depth s)))
def g (s : Counts) := U s 0 ⬝ C s
def Z (s : Counts) (y : T 1) := iter (U s 0) y (depth s+1)

theorem available (s : Counts) : Known s 0 (g s) :=
  old_ap (old_u _) (SingleSeries.old_pad _
    (old_ap (old_u _) (old_ap (old_k _) (SingleSchedule.known s (old_k _) _))))

theorem part (s : Counts) (z : T 1) :
    ∃ l t : Terms, extra s z = l ++ z :: z :: t ∧ l.length = inlet s ∧
      t.length + 3 = M s + 2*s.R := by
  obtain ⟨b,e,w⟩ := lastRun s z
  have h := bound s
  have m := many s
  have j := s.two
  have r : 3 ≤ b.length := by omega
  rw [extra,e,List.drop_append_of_le_length r,inner s z]
  rw [← List.append_assoc (copies (P s) s.R)]
  refine ⟨iter (P s) (c s) s.J :: (copies (P s) s.R ++ b.drop 3),
    copies z (s.R-2) ++ copies (prog s) (M s-1) ++ copies (F s z) s.R,rfl,?_,?_⟩
  · rw [List.length_cons,List.length_append,size,List.length_drop,inlet]
    omega
  · rw [List.length_append,List.length_append,size,size,size]
    omega

theorem escape (s : Counts) (y : T 1) :
    ∃ l : Terms, l.length + 4 = budget s ∧
      Conv (G s (F s (Z s y)) ⬝ g s) (app y l) := by
  let z := Z s y
  let d := select s k (depth s)
  obtain ⟨b,t,e,h,v⟩ := part s z
  have r := enter s z (C s)
  rw [e] at r
  have q := r.trans (skip (U s 0 ⬝ (k ⬝ d)) h (z :: z :: t))
  have w : Conv (G s (F s z) ⬝ g s) (app z (d :: (copies (k ⬝ d) s.R ++ t))) := by
    refine q.trans ((hop s _ z z t).trans ?_)
    exact lift (.ap (.refl _) (use_first s d z)) _
  have j := s.two
  obtain ⟨l,a,_,f⟩ := peelAll s k y (fun _ => True) (fun _ => trivial) (depth s)
    (copies (k ⬝ d) s.R ++ t) (by rw [List.length_append,size]; omega)
    (fun _ _ => trivial)
  rw [List.length_append,size] at a
  exact ⟨l,by unfold budget; omega,w.trans (f.trans (lift (k_two y y) _))⟩

def pads (s : Counts) := 10*s.R
def need (s : Counts) := 10*M s + 6 - budget s - s.R
def Y (s : Counts) (x : T 1) := pad (s.J * pads s) (iter (g s) x s.J)

theorem room (s : Counts) : budget s + s.R ≤ 7*M s := by
  have m : s.R ≤ M s := product s
  have u : depth s * (s.R-2) ≤ 2 * M s := by
    rw [M,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  unfold budget
  omega

theorem enough (s : Counts) : s.R < need s - (M s+1) := by
  have := room s
  have m : s.R ≤ M s := product s
  unfold need
  omega

theorem exit (s : Counts) (x : T 1) (t : Terms) (h : t.length = need s) :
    Added x (M s + 1)
      (app (G s (F s (Z s (Y s x)))) (copies (g s) s.R ++ t)) := by
  obtain ⟨l,e,a⟩ := escape s (Y s x)
  rw [SingleGrid.first,List.cons_append,app]
  have v := take a (copies (g s) (s.R-1) ++ t)
  have j := s.two
  have q := room s
  have w := count (Y s x) (l ++ (copies (g s) (s.R-1) ++ t))
  have r : s.J*pads s = 10*M s := by rw [pads,Nat.mul_left_comm,M]
  rw [List.length_append,List.length_append,size,h,show l.length + (s.R-1 + need s) =
    s.J * pads s + 1 by rw [r,need]; omega] at w
  have u := cancel _ 1 (before w v)
  obtain ⟨z,u⟩ := strip u
  cases u with
  | same f =>
    have p := power s (C s) x z s.J
    have m := count (x ⬝ iter (C s) z (s.J*s.J)) (copies (C s) (s.J*s.R))
    rw [size] at m
    rw [Nat.add_comm]
    exact before (merge (.push (.same (.refl _)) (.refl _)) m) (f.trans p)

end FrontierResearch.SingleExit

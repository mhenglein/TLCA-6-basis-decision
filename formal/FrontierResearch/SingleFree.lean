import FrontierResearch.SingleAccumulator

/-! The exit only needs the final payload run. Its location is independent of the coefficients of the appender. -/
namespace FrontierResearch.SingleFree
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleSpec SingleSpec.Notation SingleDeck SingleSpot SingleAccumulator SingleBack SingleLength

def depth (s : Spec) := 2*s.J-2
def budget (s : Spec) := 2*s.R + 3*M s + depth s*(M s-2)
def leading (s : Spec) (h : Nat) := s.J*h+s.m+1
def C (s : Spec) (h : Nat) := pad (leading s h) (op s ⬝ D s 0 (depth s))
def g (s : Spec) (h : Nat) := op s ⬝ C s h
def Z (s : Spec) (y : T 1) := iter (op s) y (depth s+1)
def Y (s : Spec) (h d : Nat) (x : T 1) := pad (s.J*d) (iter (g s h) x s.J)
def need (s : Spec) (d : Nat) := s.J*d+8-budget s-s.R

theorem closed (s : Spec) (h : Nat) : ok s (g s h) :=
  old_ap (old_u _) (SingleSeries.old_pad _ (old_ap (old_u _) (SingleBack.closed _ _ _)))

theorem part (s : Spec) (l z : T 1) (t r : Terms) (a : r.length+1 = 2*M s) :
    ∃ b v : Terms, payload s t l z ++ r = b ++ z :: z :: v ∧ b.length = leading s t.length ∧
      v.length+4 = 2*s.R+2*M s := by
  refine ⟨blocks t s.J ++ copies z s.m ++ [iter z l s.J],
    copies z (s.R-2) ++ copies l (s.R-1) ++ r,?_,?_,?_⟩
  · rw [payload,add,inner s.toCounts z]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  · rw [List.length_append,List.length_append,size,width,leading]; rfl
  · have := s.two
    rw [List.length_append,List.length_append,size,size]
    omega

theorem escape (s : Spec) (l y : T 1) (t : Terms) {f : T 1} (w : Writes f (payload s t l (Z s y)))
    (a : T 1) : ∃ r : Terms, r.length+5 = budget s ∧
      Conv (op s ⬝ f ⬝ g s t.length ⬝ a) (app y r) := by
  let z := Z s y
  let d := D s 0 (depth s)
  obtain ⟨e,u,_,q⟩ := place s w (C s t.length) a
  obtain ⟨b,v,h,j,i⟩ := part s l z t e u
  rw [h] at q
  have f1 := q.trans (skip (op s ⬝ d) j (z :: z :: v))
  have f2 := f1.trans (reduce s d z z v)
  have m := sum s d z
  rw [start,List.length_cons] at m
  rw [start,List.cons_append] at f2
  have v1 := three s
  obtain ⟨r,p,o⟩ := applyD s 0 (by decide) (depth s) y
    ((copies d (s.m-1) ++ iter d z s.J :: copies d s.R) ++ v) (by rw [List.length_append];omega)
  rw [List.length_append] at p
  exact ⟨r,by unfold budget;omega,f2.trans o⟩

theorem cheap (s : Spec) : budget s + s.R ≤ 8*(s.J*M s) := by
  have h := rise s (M s)
  have u : s.R ≤ M s := Nat.le_add_left _ _
  have v : depth s*(M s-2) ≤ 2*(s.J*M s) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  unfold budget
  omega

theorem room (s : Spec) {d : Nat} (h : 10*M s ≤ d) : 10*(s.J*M s) ≤ s.J*d := by
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ h

theorem enough (s : Spec) {d : Nat} (h : 10*M s ≤ d) :
    s.R < need s d - (s.J*M s + 1) := by
  have := room s h
  have := cheap s
  have := rise s (M s)
  have u : s.R ≤ M s := Nat.le_add_left _ _
  unfold need
  omega

theorem exit (s : Spec) (l x : T 1) (t : Terms) {d : Nat} (hd : 10*M s ≤ d)
    {f : T 1} (w : Writes f (payload s t l (Z s (Y s t.length d x))))
    (r : Terms) (e : r.length = need s d) :
    Added x (s.J*M s+1) (app (op s ⬝ f) (copies (g s t.length) s.R ++ r)) := by
  obtain ⟨q,h,v⟩ := escape s l (Y s t.length d x) t w (g s t.length)
  rw [inner,List.cons_append,List.cons_append,app,app]
  have a := take v (copies (g s t.length) (s.R-2) ++ r)
  have b := count (Y s t.length d x) (q ++ (copies (g s t.length) (s.R-2) ++ r))
  have := room s hd
  have := cheap s
  have := s.two
  rw [List.length_append,List.length_append,size,e,
    show q.length+(s.R-2+need s d) = s.J*d+1 by unfold need;omega] at b
  obtain ⟨z,u⟩ := strip (cancel _ 1 (before b a))
  cases u with
  | same f =>
    have p := SingleInitial.power s (C s t.length) x z
    have m := count x (SingleInitial.args s (C s t.length) z)
    rw [SingleInitial.widthArgs] at m
    exact before m (f.trans p)

end FrontierResearch.SingleFree

import FrontierResearch.SingleGrid

/-! Operate on an arbitrary initial segment of a stack, preserving its suffix. -/
namespace FrontierResearch.SingleDeck
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

variable {l r : Terms} {p z : T 1} {d : Nat}

theorem discard (x : T 1) (l : Terms) (h : d ≤ l.length) :
    Conv (app (pad d x) l) (app x (l.drop d)) := by
  have e := skip x (List.length_take_of_le h) (l.drop d)
  rw [List.take_append_drop] at e
  exact e

theorem rest (x : T 1) {i : Nat} (v : i ≤ l.length) (w : d+i ≤ l.length) :
    Conv (app (pad d x) (l.drop i)) (app x (l.drop (i+d))) := by
  have e := discard (d := d) x (l.drop i) (by rw [List.length_drop]; omega)
  rw [List.drop_drop] at e
  exact e

theorem nonempty (h : 1 ≤ l.length) : ∃ a t, l = a :: t := by
  cases l with
  | nil => contradiction
  | cons => exact ⟨_,_,rfl⟩

theorem two (h : 2 ≤ l.length) : ∃ a b t, l = a :: b :: t := by
  obtain ⟨a,l,rfl⟩ := nonempty (l := l) (by omega)
  rw [List.length_cons] at h
  obtain ⟨b,l,rfl⟩ := nonempty (l := l) (by omega)
  exact ⟨_,_,_,rfl⟩

theorem pairEnd (a : T 1) (e : l.length = d) :
    Conv (app (pad d p) (l ++ [a,a])) (p ⬝ a ⬝ a) := skip _ e _

theorem go (s : Counts) (m : Nat) (a b x : T 1) (t : Terms) :
    Conv (app (U s m ⬝ a) (b :: x :: t))
      (app b (copies a m ++ iter a x s.J :: copies a s.R ++ t)) :=
  take (SingleGrid.step s m a b x) _

theorem hop (s : Counts) (a b x : T 1) (t : Terms) :
    Conv (app (U s 0 ⬝ a) (b :: x :: t))
      (app b (iter a x s.J :: (copies a s.R ++ t))) :=
  go s 0 a b x t

theorem peel (s : Counts) (a w p : T 1) (t : Terms) :
    Conv (app (U s 0 ⬝ a) (pad (s.R+1) p :: w :: t)) (app p t) := by
  refine (hop s a _ w t).trans ?_
  have e : (iter a w s.J :: copies a s.R).length = s.R+1 := by rw [List.length_cons,size]
  exact skip p e _

theorem beginBlock {i : Nat} (l : Terms) (h : 1 ≤ i) :
    blocks l i = l ++ blocks l (i-1) := by
  cases i with
  | zero => contradiction
  | succ => exact front _ _

theorem once (p : T 1) {i : Nat} (h : 1 ≤ i) :
    copies p i = p :: copies p (i-1) := by
  cases i with
  | zero => contradiction
  | succ => exact SingleList.first _ _

theorem both (p : T 1) {i : Nat} (h : 2 ≤ i) :
    copies p i = p :: p :: copies p (i-2) := by
  rw [once p (by omega),once p (by omega),Nat.sub_sub]

theorem ends (s : Counts) (p : T 1) :
    copies p s.R = copies p (s.R-2) ++ [p,p] := by
  have e := s.two
  have t := SingleList.split p (s.R-2) 2
  rw [show s.R-2+2 = s.R by omega] at t
  exact t

end FrontierResearch.SingleDeck

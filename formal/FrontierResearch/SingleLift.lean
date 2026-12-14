import FrontierResearch.SingleGrid

/-! With no leading copies, U p lifts a unary program and adds R
copies of p on the right. Two such lifts give a fixed list. -/
namespace FrontierResearch.SingleLift
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)
open SingleLine (power_add)

def M (s : Counts) := s.J*s.R
def base (s : Counts) := M s + (s.R + s.R)
def h (s : Counts) := (s.J+1)*base s + s.R
def N (s : Counts) := s.J*s.J*h s + (s.R + M s)
def total (s : Counts) := (s.J+1)*N s

def H (s : Counts) (p a : T 1) := W s 0 (U s 0 ⬝ p) (U s 0 ⬝ a)
def L (s : Counts) (c a p b : T 1) := W s 0 (H s c a) (H s p b)

def slots (s : Counts) (p a : T 1) : Terms :=
  iter p (iter a (U s 0 ⬝ p) s.J) (s.J*s.J) ::
    (copies p (M s) ++ copies a s.R ++ copies (U s 0 ⬝ p) (s.R-1))

def layout (s : Counts) (c a p b : T 1) :=
  blocks (slots s c a) s.J ++ slots s p b ++ copies (H s c a) s.R

def state (s : Counts) (l z : T 1) := iter (U s 0 ⬝ l) (U s 0 ⬝ z) s.J

def frame (s : Counts) (t : Terms) (l z : T 1) : Terms :=
  blocks t (s.J*s.J) ++ iter z l s.J :: (copies z s.R ++ copies l (M s-1))

theorem power (s : Counts) (p y w : T 1) (d : Nat) :
    Conv (iter (U s 0 ⬝ p) y d ⬝ w)
      (app (y ⬝ iter p w (d*s.J)) (copies p (d*s.R))) := by
  induction d generalizing w with
  | zero => rw [Nat.zero_mul,Nat.zero_mul]; exact .refl _
  | succ i ih =>
    rw [Nat.succ_mul,Nat.succ_mul,power_add p,SingleList.split,append]
    exact (SingleGrid.run s 0 p _ w).trans (lift (ih _) _)

theorem write (s : Counts) (p a : T 1) : Writes (H s p a) (slots s p a) := by
  intro x
  have v := SingleGrid.run s 0 (U s 0 ⬝ p) (U s 0 ⬝ a) x
  rw [SingleGrid.first,app] at v
  have w := SingleGrid.run s 0 a (iter (U s 0 ⬝ p) x s.J) (U s 0 ⬝ p)
  rw [slots,app,append,append]
  exact v.trans (lift (w.trans (lift (power s p x _ s.J) _)) _)

theorem length (s : Counts) (p a : T 1) : (slots s p a).length = base s := by
  have := s.two
  simp only [slots,List.length_cons,List.length_append,size,base]
  omega

theorem full (s : Counts) (c a p b : T 1) :
    Writes (L s c a p b) (layout s c a p b) :=
  SingleGrid.pair s 0 (write s c a) (write s p b)

theorem span (s : Counts) (c a p b : T 1) : (layout s c a p b).length = h s := by
  simp only [layout,List.length_append,width,length,size,h,Nat.succ_mul]

theorem reach (s : Counts) (l z : T 1) (t : Terms) (w : Writes l t) :
    Writes (state s l z) (frame s t l z) := by
  intro x
  have v := power s l (U s 0 ⬝ z) x s.J
  have hp : 1 ≤ s.J*s.R := Nat.le_trans (Nat.le_trans (by decide) s.two) (product s)
  rw [show s.J*s.R = s.J*s.R-1+1 by omega,SingleList.first,app] at v
  rw [frame,append,app,append]
  have r := SingleGrid.run s 0 z (iter l x (s.J*s.J)) l
  exact v.trans (lift (r.trans (lift (.ap (times w _ _) (.refl _)) _)) _)

theorem area (s : Counts) (l z : T 1) {t : Terms} (w : t.length = h s) :
    (frame s t l z).length = N s := by
  have hp : s.R ≤ M s := product s
  have := s.two
  simp only [frame,List.length_append,width,w,List.length_cons,size,N]
  omega

theorem known (s : Counts) {p a : T 1} (v : Known s 0 p) (w : Known s 0 a) :
    Known s 0 (H s p a) :=
  SingleMany.old_call (old_ap (old_u _) v) (old_ap (old_u _) w)

end FrontierResearch.SingleLift

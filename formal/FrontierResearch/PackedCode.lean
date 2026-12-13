import FrontierResearch.Pair
import FrontierResearch.Rank

/-! An input serves both as the switch and as the first field. A term
coding a field returns the third delay on self-application. -/
namespace FrontierResearch.PackedCode
open T Parallel

def switch {α} (ap : α → α → α) (x : α) : α :=
  let w := ap x x
  let e := ap w w
  ap (ap e e) w

def decode {α} (ap : α → α → α) (x : α) := ap x (ap x x)

def tower : Nat → T n
  | 0 => k
  | i+1 => k ⬝ tower i

theorem drop (i : Nat) (x : T n) : Conv (tower (i+1) ⬝ x) (tower i) := k_two _ _

theorem select {x : T n} {i} (w : Conv (x ⬝ x) (tower i)) :
    Conv (switch T.ap x) (tower i ⬝ tower i ⬝ (tower i ⬝ tower i) ⬝ tower i) :=
  .ap (.ap (.ap w w) (.ap w w)) w

theorem onK : Conv (switch T.ap (k : T n)) k := by
  refine (select (i := 1) (.refl _)).trans ?_
  have h : Conv (tower 1 ⬝ tower 1 : T n) k := drop 0 _
  exact (Conv.ap (.ap h h) (.refl _)).trans (k_two _ _)

theorem onKK : Conv (switch T.ap (k ⬝ k : T n)) (k ⬝ k) := by
  refine (select (i := 0) (k_two _ _)).trans ?_
  exact .ap (k_two k _) (.refl _)

theorem onCode {x : T n} (w : Conv (x ⬝ x) (tower 3)) :
    Conv (switch T.ap x) k := by
  refine (select w).trans ?_
  have h : Conv (tower 3 ⬝ tower 3 : T n) (tower 2) := drop 2 _
  exact (Conv.ap (.ap h h) (.refl _)).trans
    ((Conv.ap (drop 1 _) (.refl _)).trans (drop 0 _))

def iter (e z : T n) : Nat → T n
  | 0 => z
  | i+1 => e ⬝ iter e z i

theorem delay (i : Nat) :
    Conv (iter (tower 2 ⬝ tower 2 ⬝ tower 2 : T n) (tower 2) i) (tower (i+2)) := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    have erase : Conv (tower 2 ⬝ tower 2 ⬝ tower 2 : T n) k :=
      (Conv.ap (drop 1 _) (.refl _)).trans (drop 0 _)
    exact .ap erase ih

/-- The first argument of the six is fixed in a code. The other five can
depend on the incoming term without affecting the count. -/
def Code (c : T n) :=
  ∀ h, ∃ b d e f g, Conv (c ⬝ h) (h ⬝ tower 14 ⬝ b ⬝ d ⬝ e ⬝ f ⬝ g)

theorem self {c : T n} (h : Code c) : Conv (c ⬝ c) (tower 3) := by
  obtain ⟨b,d,e,f,g,p⟩ := h c
  obtain ⟨i,j,l,m,r,q⟩ := h (tower 14)
  refine p.trans ?_
  have step {u : T n} {t : Nat} (z : T n) (e : Conv u (tower (t+1))) :
      Conv (u ⬝ z) (tower t) := (Conv.ap e (.refl _)).trans (drop _ _)
  have a := step r (step m (step l (step j (step i (drop 13 (tower 14))))))
  exact (Conv.ap (.ap (.ap (.ap (.ap (q.trans a) (.refl b)) (.refl d)) (.refl e))
    (.refl f)) (.refl g)).trans (step g (step f (step e (step d (step b (.refl (tower 8)))))))

theorem fourth (a b c d e : T n) :
    Conv (tower 3 ⬝ a ⬝ b ⬝ c ⬝ (tower 3 ⬝ tower 3 ⬝ tower 3 ⬝ tower 3 ⬝ d) ⬝ e ⬝ tower 3) d := by
  have first (x y z : T n) : Conv (tower 3 ⬝ x ⬝ y ⬝ z) k :=
    (Conv.ap ((Conv.ap (drop 2 _) (.refl _)).trans (drop 1 _)) (.refl _)).trans (drop 0 _)
  let t := tower 3 ⬝ tower 3 ⬝ tower 3 ⬝ tower 3 ⬝ d
  have q := (Conv.ap (.ap (first a b c) (.refl t)) (.refl e)).trans (k_two t e)
  exact (Conv.ap q (.refl _)).trans ((Conv.ap (.ap (first _ _ _) (.refl d))
    (.refl _)).trans (k_two d _))

theorem sel_ext {s t : T n} (eq : Conv s t) (a b : T n) :
    Conv (PairBuild.sel s a b) (PairBuild.sel t a b) :=
  .ap (.ap (.ap eq (.ap eq (.refl _))) (.refl _)) eq

theorem left {s : T n} (eq : Conv s k) (a b : T n) :
    Conv (PairBuild.sel s a b) a := (sel_ext eq a b).trans (PairBuild.sel_k _ _)

theorem right {s : T n} (eq : Conv s (k ⬝ k)) (a b : T n) :
    Conv (PairBuild.sel s a b) b := (sel_ext eq a b).trans (PairBuild.sel_kk _ _)

theorem strip {s : T n} (eq : Conv s (k ⬝ k)) (p z : T n) (i : Nat) :
    Conv (PairBuild.nest s p z i) z := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact (right eq _ _).trans ih

end FrontierResearch.PackedCode

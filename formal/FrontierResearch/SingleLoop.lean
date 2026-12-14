import FrontierResearch.SingleSharp

/-! A projection for U a b x = b (a x) b. Each controller acts by a
fixed number of applications. The argument in the remaining positions
can depend on the input and need never be evaluated. -/
namespace FrontierResearch.SingleLoop
open T SingleWire
open SingleFour (loop)
open SingleSeries (pad)
open LastBlock (basis)

abbrev VU : T n := u loop
abbrev v (a b : T n) := VU ⬝ a ⬝ b
abbrev tower (j : Nat) : T n := pad j k

variable {n : Nat} {a b : T n}

theorem push (h : Conv a b) (x : T n) : Conv (a ⬝ x) (b ⬝ x) :=
  .ap h (.refl _)

theorem arg (x : T n) (h : Conv a b) : Conv (x ⬝ a) (x ⬝ b) :=
  .ap (.refl _) h

theorem act (t b x : T n) : Conv (v t b ⬝ x) (b ⬝ (t ⬝ x) ⬝ b) :=
  (push (RankPack.two loop.term t b) x).trans (Conv.beta loop.term x (cons b (cons t Empty.elim)))

theorem eat (d : Nat) (x y : T n) : Conv (pad (d+1) x ⬝ y) (pad d x) := k_two _ _

theorem drop (d : Nat) (x : T n) : Conv (tower (d+1) ⬝ x) (tower d) := k_two _ _

def one : T n := v k (VU ⬝ k)

def first (d : T n) := v (VU ⬝ (k ⬝ d)) (VU ⬝ k)

def second (d : T n) := v VU (VU ⬝ (k ⬝ (VU ⬝ (k ⬝ d))))

theorem one_act (x : T n) : Conv (one ⬝ x) (x ⬝ (k ⬝ x)) :=
  (act _ _ _).trans ((act _ _ _).trans (push (k_two _ _) _))

theorem first_act (d x : T n) :
    Conv (first d ⬝ x) (x ⬝ d ⬝ x ⬝ (v (k ⬝ d) x)) := by
  let m := v (k ⬝ d) x
  have l : Conv (m ⬝ (k ⬝ (VU ⬝ k))) (x ⬝ d ⬝ x) :=
    (act _ _ _).trans (push (arg _ (k_two _ _)) _)
  exact (act _ _ _).trans ((act _ _ _).trans (push l _))

theorem second_act (d x : T n) :
    Conv (second d ⬝ x) (x ⬝ (VU ⬝ x) ⬝ d ⬝ (x ⬝ (VU ⬝ x))) := by
  let e := VU ⬝ (k ⬝ d)
  have q : Conv ((k ⬝ e) ⬝ (VU ⬝ (k ⬝ e))) e := k_two _ _
  exact (act _ _ _).trans ((act _ _ _).trans
    ((push (arg _ q) _).trans ((act _ _ _).trans
      ((act _ _ _).trans (push (arg _ (k_two _ _)) _)))))

def A : Nat → T n
  | 1 => one
  | 2 => second (tower 11)
  | 3 => second (tower 19)
  | 4 => second (tower 27)
  | _ => first (tower 30)

def Q (z : T n) : Nat → T n
  | 0 => VU ⬝ z
  | j+1 => v (A (j+1)) (Q z j)

theorem first_cost (s : Nat) (d : T n) : Conv (first d ⬝ tower (s+3)) (tower s) :=
  (first_act _ _).trans ((push (push (drop (s+2) _) _) _).trans
    ((push (drop (s+1) _) _).trans (drop s _)))

theorem second_cost (s : Nat) (d : T n) : Conv (second d ⬝ tower (s+3)) (tower s) :=
  (second_act _ _).trans ((push (push (drop (s+2) _) _) _).trans
    ((push (drop (s+1) _) _).trans (drop s _)))

theorem cost (j s : Nat) :
    Conv (A (n := n) (j+2) ⬝ tower (s+3)) (tower s) := by
  match j with
  | 0 | 1 | 2 => exact second_cost s _
  | j+3 => exact first_cost s _

theorem q_one (z y : T n) : Conv (Q z 1 ⬝ y)
    (y ⬝ (k ⬝ y) ⬝ (z ⬝ (VU ⬝ z)) ⬝ (one ⬝ y)) :=
  (act _ _ _).trans ((act _ _ _).trans (push (push (one_act y) _) _))

theorem q_drop (z : T n) (j s : Nat) :
    Conv (Q z (j+1) ⬝ tower (s + 4*j + 3)) (tower s) := by
  induction j generalizing s with
  | zero =>
    exact (q_one _ _).trans ((push (push (drop (s+2) _) _) _).trans
      ((push (drop (s+1) _) _).trans (drop s _)))
  | succ j ih =>
    have num : s + 4*(j+1) + 3 = (s+1 + 4*j + 3)+3 := by omega
    rw [num]
    have p := (arg (Q z (j+1)) (cost j (s+1 + 4*j + 3))).trans (ih (s+1))
    exact (act _ _ _).trans ((push p _).trans (drop s _))

theorem trigger (j : Nat) (h : Conv (A (j+2) ⬝ a) (tower (4*j+3)))
    (z w : T n) : Conv (Q z (j+2) ⬝ a ⬝ w) (Q z (j+1)) := by
  have q := q_drop z j 0
  rw [Nat.zero_add] at q
  have p := (arg (Q z (j+1)) h).trans q
  exact (push (act _ _ _) _).trans ((push (push p _) _).trans (k_two _ _))

def frame (i : Nat) : T n :=
  if i ≤ 8 then VU ⬝ A (9-i) else if i = 9 then VU else k

def P : Nat → T n
  | 0 => k
  | i+1 => v (frame (i+1)) (P i)

theorem p_step (i : Nat) (y : T n) :
    Conv (P (i+1) ⬝ y) (P i ⬝ (frame (i+1) ⬝ y) ⬝ P i) := act _ _ _

theorem p_one (x : T n) : Conv (P 1 ⬝ x) (frame 1 ⬝ x) :=
  (p_step 0 _).trans (k_two _ _)

def Drops (p : T n) (m : Nat) := ∀ z, Conv (p ⬝ z) (tower m)

theorem next (h : Drops a (m+1)) (t : T n) : Drops (v t a) m :=
  fun z => (act t a z).trans ((push (h _) _).trans (drop m _))

theorem consume (i : Nat) (lim : i < 8) (d : Nat) (h : Drops a (d + 2*i + 1)) :
    Drops (P (i+1) ⬝ a) d := by
  induction i generalizing d a with
  | zero => exact fun z => (push (p_one a) z).trans (next h _ z)
  | succ i ih =>
    have q : frame (n := n) (i+2) = VU ⬝ A (9-(i+2)) := by
      unfold frame
      rw [if_pos (by omega)]
    rw [show d+2*(i+1)+1 = (d+1+2*i+1)+1 by omega] at h
    have e := ih (by omega) (d+1) (next h (A (9-(i+2))))
    intro z
    have v := p_step (i+1) a
    rw [q] at v
    exact (push (v.trans (e _)) z).trans (drop d _)

theorem early (i d : Nat) (lim : i < 8) (v : d+1+2*i+1 = 29) :
    Conv (first (tower 30) ⬝ P (n := n) (i+1)) (tower d) := by
  have h : Drops (tower (n := n) 30) (d+1+2*i+1) := by
    rw [v]
    exact drop 29
  exact (first_act _ _).trans ((push (consume i lim (d+1) h _) _).trans (drop d _))

theorem t8 : Conv (A (n := n) 8 ⬝ P 1) (tower 27) := early 0 27 (by decide) rfl
theorem t7 : Conv (A (n := n) 7 ⬝ P 3) (tower 23) := early 2 23 (by decide) rfl
theorem t6 : Conv (A (n := n) 6 ⬝ P 5) (tower 19) := early 4 19 (by decide) rfl
theorem t5 : Conv (A (n := n) 5 ⬝ P 7) (tower 15) := early 6 15 (by decide) rfl

def feed (x : T n) : Nat → T n
  | 0 => x
  | i+1 => feed x i ⬝ P (i+1)

def frames : Nat → T n → T n
  | 0, x => x
  | i+1, x => frames i (frame (i+1) ⬝ x)

theorem unfold_p (i : Nat) (x : T n) :
    Conv (P (i+1) ⬝ x) (feed (frames (i+1) x) i) := by
  induction i generalizing x with
  | zero => exact p_one x
  | succ i ih => exact (p_step _ _).trans (push (ih _) _)

theorem p9 (x : T n) : Conv (P 9 ⬝ x) (Q x 4) := by
  have a : Conv (feed (Q x 8) 2) (Q x 7) := trigger 6 t8 x _
  have b : Conv (feed (Q x 8) 4) (Q x 6) :=
    (push (push a _) _).trans (trigger 5 t7 x _)
  have d : Conv (feed (Q x 8) 6) (Q x 5) :=
    (push (push b _) _).trans (trigger 4 t6 x _)
  exact (unfold_p 8 x).trans ((push (push d _) _).trans (trigger 3 t5 x _))

/-- At the three smaller indices the first input opens a Q and the
second input is the tower. One more argument removes one more layer. -/
theorem late (j d : Nat) (z : T n) (h : Conv (a ⬝ (VU ⬝ a)) (Q z (j+1))) :
    Conv (second (tower (d+1+4*j+3)) ⬝ a) (tower d) :=
  (second_act _ _).trans ((push ((push h _).trans (q_drop z j (d+1))) _).trans (drop d _))

theorem t4 : Conv (A (n := n) 4 ⬝ P 9) (tower 11) := late 3 11 _ (p9 _)

theorem pair_step (m j : Nat) (h : Conv (A (j+2) ⬝ P (n := n) (m+9)) (tower (4*j+3)))
    (x z : T n) (e : Conv (P (m+9) ⬝ pad 2 x) (Q z (j+2))) :
    Conv (P (m+11) ⬝ x) (Q z (j+1)) := by
  have p : frame (n := n) (m+10) = k := by
    unfold frame
    rw [if_neg (by omega),if_neg (by omega)]
  have q : frame (n := n) (m+11) = k := by
    unfold frame
    rw [if_neg (by omega),if_neg (by omega)]
  have a := p_step (m+10) x
  have b := p_step (m+9) (k ⬝ x)
  rw [q] at a
  rw [p] at b
  exact a.trans ((push (b.trans (push e _)) _).trans (trigger j h z _))

theorem p11 (x : T n) : Conv (P 11 ⬝ x) (Q (pad 2 x) 3) :=
  pair_step 0 2 t4 _ _ (p9 _)

theorem t3 : Conv (A (n := n) 3 ⬝ P 11) (tower 7) := late 2 7 _ (p11 _)

theorem p13 (x : T n) : Conv (P 13 ⬝ x) (Q (pad 4 x) 2) :=
  pair_step 2 1 t3 _ _ (p11 _)

theorem t2 : Conv (A (n := n) 2 ⬝ P 13) (tower 3) := late 1 3 _ (p13 _)

theorem p15 (x : T n) : Conv (P 15 ⬝ x) (Q (pad 6 x) 1) :=
  pair_step 4 0 t2 _ _ (p13 _)

theorem last (x : T n) : Conv (P 16 ⬝ x) (Q (pad 7 x) 1 ⬝ P 15) :=
  (p_step 15 _).trans (push (p15 _) _)

theorem four (x z y : T n) : Conv (Q z 1 ⬝ pad 6 x ⬝ y) (pad 2 x) := by
  have a := push (q_one z (pad 6 x)) y
  exact a.trans ((push (push (push (eat 5 x _) _) _) _).trans
    ((push (push (eat 4 x _) _) _).trans ((push (eat 3 x _) _).trans (eat 2 x _))))

/-- The 259-leaf operator acts as the depth-two projection. -/
theorem projection (x : T n) : Conv (P 16 ⬝ x) (pad 2 x) := by
  let z := pad 7 x
  have a : Conv (one ⬝ P (n := n) 15) (Q (pad 6 (k ⬝ P 15)) 1) :=
    (one_act _).trans (p15 _)
  have b := (act (A 1) (Q z 0) (P 15)).trans (act z _ _)
  exact (last x).trans (b.trans ((push (Conv.ap a (eat 6 x _)) _).trans (four _ _ _)))

end FrontierResearch.SingleLoop

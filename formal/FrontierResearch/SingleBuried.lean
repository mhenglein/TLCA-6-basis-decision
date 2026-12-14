import FrontierResearch.SingleDiagonal

/-! A nested first operand and a trailing tree on a and a b. A visible
operator always leaves at least one K wrapper. The two binders may be
in either order, with no restriction on the number of buried copies. -/
namespace FrontierResearch.SingleBuried
open SingleTrace SingleExtract SingleVisible
open SingleDiagonal (iter run_iter store_iter iter_old)
open SingleShape (letter)
open SinglePower (times)
open TriadRows (Row hole)
open LastBlock (basis)

inductive Tail (i : Bool) : Row → Prop
  | leaf : Tail i (letter i)
  | pair : Tail i (.fork (letter i) (letter (!i)))
  | join {a b} : Tail i a → Tail i b → Tail i (.fork a b)

def rule (i : Bool) (j : Nat) (q : Row) : Row :=
  .fork (times Body.fork (letter i) hole (j+2)) q

def side (i : Bool) (q : Row) (a b : Raw) :=
  if i then run b a .k q else run a b .k q

def call (i : Bool) (a b : Raw) :=
  if i then .u ⋄ b ⋄ a else .u ⋄ a ⋄ b

theorem side_eq (t : Tail i q) (a b z : Raw) :
    (if i then run b a z q else run a b z q) = side i q a b := by
  induction t with
  | leaf | pair => cases i <;> rfl
  | join _ _ f g =>
    cases i <;> simp only [side,run,Bool.false_eq_true, if_false,if_true] at * <;> rw [f,g]

theorem move (t : Tail i q) (j : Nat) (a b z : Raw) :
    Step (rule i j q) (call i a b ⋄ z) (iter a z (j+2) ⋄ side i q a b) := by
  have e := side_eq t a b z
  cases i with
  | false =>
    have v := Step.u (c := rule false j q) (a := a) (b := b) (z := z)
    unfold rule at v
    rw [run,run_iter] at v
    change run a b z q = _ at e
    rw [e] at v
    exact v
  | true =>
    have v := Step.u (c := rule true j q) (a := b) (b := a) (z := z)
    unfold rule at v
    rw [run,run_iter] at v
    change run b a z q = _ at e
    rw [e] at v
    exact v

theorem unmarked (_t : Tail i q) (ha : old a) (hb : old b) : old (side i q a b) := by
  cases i
  · exact run_old q ha hb trivial
  · exact run_old q hb ha trivial

theorem buried (t : Tail i q) (ha : old a) : Store (a ⋄ X) (side i q a X) := by
  induction t with
  | leaf => cases i <;> exact .plain ha
  | pair => cases i <;> exact .source
  | join _ _ f g => cases i <;> exact .ap f g

def Box (c : Row) (p : Raw) := ∃ d, ∀ y, Eqn c (p ⋄ y) (iter .k y (d+1))

theorem back (e : Eqn c p q) (b : Box c q) : Box c p := by
  obtain ⟨d,v⟩ := b
  exact ⟨d,fun y => (left e y).trans (v y)⟩

theorem delay (e : Eqn c x (iter .k y r)) (n : Nat) :
    Eqn c (iter .k x n) (iter .k y (r+n)) := by
  induction n with
  | zero => exact e
  | succ _ ih => exact right .k ih

theorem repeated (b : Box c a) (j : Nat) :
    ∃ d, ∀ x w, Eqn c (iter a x (j+2) ⋄ w) (iter .k x (d+1)) := by
  obtain ⟨d,h⟩ := b
  have go (i : Nat) (x : Raw) :
      Eqn c (iter a x i) (iter .k x (i*(d+1))) := by
    induction i with
    | zero => rw [Nat.zero_mul]; exact .refl _
    | succ i ih =>
      rw [Nat.succ_mul]
      exact (h _).trans (delay ih _)
  refine ⟨(j+1)*(d+1)+d-1,fun x w => ?_⟩
  have e := go (j+2) x
  have pos : 1 ≤ (j+1)*(d+1)+d := by rw [Nat.succ_mul]; omega
  rw [Nat.succ_mul (j+1),← Nat.add_assoc] at e
  rw [Nat.sub_add_cancel pos]
  exact (left e w).trans (k_two _ _)

theorem used (t : Tail i q) (ha : old a) (hb : old b) (v : Every old l)
    (s : End c (stack (iter a X (j+2) ⋄ side i q a b) l) n) : Can c (a ⋄ X) n :=
  extract s (apply_old (.ap (store_iter ha _) (.plain (unmarked t ha hb))) v)

theorem erased_case (t : Tail i q) (ha : old a) (hz : old z) (v : Every old l)
    (s : End c (stack (iter a z (j+2) ⋄ side i q a X) l) n)
    (smaller : Can c (a ⋄ X) n → Box c a) : False := by
  have b := smaller (extract s
    (apply_old (.ap (.plain (iter_old ha hz _)) (buried t ha)) v))
  obtain ⟨d,h⟩ := repeated b j
  exact none_old (switch (h z _) (path s)) (iter_old (a := .k) trivial hz (d+1)) v

theorem visible (t : Tail i q)
    (e : End (rule i j q) (stack (p ⋄ X) l) n)
    (hp : old p) (v : Every old l) : Box (rule i j q) p := by
  induction n using Nat.strongRecOn generalizing p l with
  | ind n ih =>
    have prior {a k} (le : n = k+1) (ha : old a) (m : Can (rule i j q) (a ⋄ X) k) :
        Box (rule i j q) a := by
      obtain ⟨s,z,w,b,f⟩ := m
      exact ih z (by omega) f ha w
    rcases classify (rule i j q) p with ⟨_,_,m⟩ | ⟨_,m⟩ | tag
    · exact (inert m e).elim
    · obtain ⟨k,rfl,h⟩ := drop (Step.left m) e
      exact back (SingleLive.equation m) (ih k (Nat.lt_succ_self _) h (step_old m hp) v)
    cases tag with
    | k => exact ⟨0,fun _ => .refl _⟩
    | k1 =>
      obtain ⟨_,_,r⟩ := drop Step.k e
      exact (none_old (path r) hp.2 v).elim
    | u =>
      cases l with
      | nil => exact (short .u1 e).elim
      | cons a l =>
        obtain ⟨ha,v⟩ := pop v
        cases l with
        | nil => exact (short .u2 e).elim
        | cons z l =>
          obtain ⟨hz,v⟩ := pop v
          cases i with
          | false =>
            obtain ⟨_,_,r⟩ := drop (l := l) (move t j X a z) e
            exact (applied (l := side false q X a :: l) (path r)).elim
          | true =>
            obtain ⟨_,eq,r⟩ := drop (l := l) (move t j a X z) e
            exact (erased_case t ha hz v r (prior eq ha)).elim
    | @u1 a =>
      cases l with
      | nil => exact (short .u2 e).elim
      | cons z l =>
        obtain ⟨hz,v⟩ := pop v
        cases i with
        | false =>
          obtain ⟨_,eq,r⟩ := drop (l := l) (move t j a X z) e
          exact (erased_case t hp.2 hz v r (prior eq hp.2)).elim
        | true =>
          obtain ⟨_,_,r⟩ := drop (l := l) (move t j X a z) e
          exact (applied (l := side true q X a :: l) (path r)).elim
    | @u2 a b =>
      cases i with
      | false =>
        obtain ⟨_,eq,r⟩ := drop (l := l) (move t j a b X) e
        obtain ⟨d,h⟩ := repeated (prior eq hp.1.2 (used t hp.1.2 hp.2 v r)) j
        exact ⟨d,fun x => (SingleLive.equation (move t j a b x)).trans (h x _)⟩
      | true =>
        obtain ⟨_,eq,r⟩ := drop (l := l) (move t j b a X) e
        obtain ⟨d,h⟩ := repeated (prior eq hp.2 (used t hp.2 hp.1.2 v r)) j
        exact ⟨d,fun x => (SingleLive.equation (move t j b a x)).trans (h x _)⟩

theorem blocked (t : Tail i q) (j : Nat) : ¬ Complete (basis (rule i j q)) := by
  intro h
  obtain ⟨p,hp,s⟩ := SingleTrace.identity h
  obtain ⟨_,r⟩ := count s
  obtain ⟨d,v⟩ := visible (l := []) t r hp (nil _)
  obtain ⟨_,u⟩ := count (bare ((v X).symm.trans (eqn s)))
  exact short .k1 u

end FrontierResearch.SingleBuried

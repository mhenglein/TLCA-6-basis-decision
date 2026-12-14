import FrontierResearch.SingleFour
import FrontierResearch.SingleVisible

/-! Iterated diagonals a z (aⁿ b) with n positive, in both orders.
Necessary actions of an X-free operator whose first argument can supply
a bare head on some stack. The stack entries can be arbitrary X-free
terms, including active ones. -/
namespace FrontierResearch.SingleDiagonal
open SingleTrace SingleExtract SingleVisible
open SingleShape (letter)
open SinglePower (times)
open TriadRows (Row hole)
open LastBlock (basis)

def d (i : Bool) (j : Nat) : Row :=
  .fork (.fork (letter i) hole) (times Body.fork (letter i) (letter (!i)) (j+1))

abbrev iter (a x : Raw) (j : Nat) := times Raw.ap a x j

theorem run_iter (p q : Row) (j : Nat) :
    run a b z (times Body.fork p q j) = iter (run a b z p) (run a b z q) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [times,run,ih]; rfl

theorem stepA (j : Nat) (a b z : Raw) :
    Step (d false j) (.u ⋄ a ⋄ b ⋄ z) (a ⋄ z ⋄ iter a b (j+1)) := by
  have v := Step.u (c := d false j) (a := a) (b := b) (z := z)
  unfold d at v
  rw [run,run_iter] at v
  exact v

theorem stepB (j : Nat) (a b z : Raw) :
    Step (d true j) (.u ⋄ b ⋄ a ⋄ z) (a ⋄ z ⋄ iter a b (j+1)) := by
  have v := Step.u (c := d true j) (a := b) (b := a) (z := z)
  unfold d at v
  rw [run,run_iter] at v
  exact v

theorem iter_old (a₀ : old a) (x₀ : old x) (j : Nat) : old (iter a x j) := by
  induction j with
  | zero => exact x₀
  | succ _ ih => exact ⟨a₀,ih⟩

theorem store_iter (a₀ : old a) (j : Nat) : Store (a ⋄ X) (iter a X (j+1)) := by
  induction j with
  | zero => exact .source
  | succ _ ih => exact .ap (.plain a₀) ih

def Cancels (c : Row) (p : Raw) :=
  ∀ x y, Eqn c (p ⋄ x ⋄ (p ⋄ y)) (x ⋄ y)

theorem cancel_iter (t : Cancels c a) (x y : Raw) (j : Nat) :
    Eqn c (iter a x j ⋄ iter a y j) (x ⋄ y) := by
  induction j with
  | zero => exact .refl _
  | succ j ih => exact (t _ _).trans ih

inductive Acts : Bool → Nat → Raw → Prop
  | first {i j p} : (∀ x, Eqn (d i j) (p ⋄ x) x) → Acts i j p
  | keep {i j p} : (∀ x y, Eqn (d i j) (p ⋄ x ⋄ y) x) → Acts i j p
  | cancel {j p} : Cancels (d false j) p → Acts false j p
  | reverse {j p} : (∀ x y z,
      Eqn (d true j) (p ⋄ x ⋄ y ⋄ z) (y ⋄ z ⋄ iter y x (j+1))) → Acts true j p

theorem back (e : Eqn (d i j) p q) (a : Acts i j q) : Acts i j p := by
  cases a with
  | first t => exact .first (fun x => (left e x).trans (t _))
  | keep t => exact .keep (fun x y => (left (left e x) y).trans (t _ _))
  | cancel t =>
    exact .cancel (fun x y => (Conv.ap (left e x) (left e y)).trans (t _ _))
  | reverse t =>
    exact .reverse (fun x y z => (left (left (left e x) y) z).trans (t _ _ _))

theorem front (a : Acts false j p) (v : Every old l) (y : Raw) (hy : old y)
    (s : End (d false j) (stack (p ⋄ y ⋄ iter p X (j+1)) l) n) :
    Acts false j (.u ⋄ p) := by
  have complete (t : Cancels (d false j) p) : Acts false j (.u ⋄ p) := by
    have u (x z : Raw) : Eqn (d false j) (.u ⋄ p ⋄ x ⋄ z) (z ⋄ iter p x j) :=
      (SingleLive.equation (stepA j p x z)).trans (t _ _)
    exact .cancel (fun x z => (u x _).trans ((u z _).trans (cancel_iter t x z j)))
  cases a with
  | first t => exact complete (fun x z => .ap (t x) (t z))
  | keep t => exact (none_old (switch (t _ _) (path s)) hy v).elim
  | cancel t => exact complete t

/-- (a b) X cannot supply bare X if a acts like the reverse rule. -/
theorem impossible
    (r : ∀ x y z, Eqn (d true j) (a ⋄ x ⋄ y ⋄ z) (y ⋄ z ⋄ iter y x (j+1)))
    (s : Can (d true j) (a ⋄ b ⋄ X) n) : False := by
  obtain ⟨l,_,_,_,h⟩ := s
  cases l with
  | nil => exact over ((r b X F).symm.trans (left (eqn (path h)) F))
  | cons z l =>
    have v := switch (l := l) (r b X z) (path h)
    exact applied (l := iter X b (j+1) :: l) v

theorem again
    (r : ∀ x y z, Eqn (d true j) (a ⋄ x ⋄ y ⋄ z) (y ⋄ z ⋄ iter y x (j+1)))
    (ha : old a) (hb : old b) (v : Every old l)
    (s : Path (d true j) (stack (a ⋄ X ⋄ iter a b (j+1)) l) X) : False := by
  let A := a ⋄ iter a b j
  have use (y : Raw) : Eqn (d true j) (a ⋄ X ⋄ A ⋄ y)
      (y ⋄ iter A X (j+1) ⋄ iter y (iter a b j) (j+1)) :=
    (r _ _ _).trans (r _ _ _)
  cases l with
  | nil => exact opposite ((use F).symm.trans (left (eqn s) F))
  | cons y l =>
    obtain ⟨hy,hl⟩ := pop v
    obtain ⟨_,e⟩ := count (switch (l := l) (use y) s)
    have w := iter_old ha hb j
    have h := store_iter (a := A) ⟨ha,w⟩ j
    exact impossible r (extract e
      (apply_old (.ap (.ap (.plain hy) h) (.plain (iter_old hy w _))) hl))

theorem two (ha : old a) (hb : old b) (v : Every old l) (t : Acts i j a)
    (s : End (d i j) (stack (a ⋄ X ⋄ iter a b (j+1)) l) n)
    (e : ∀ x, Eqn (d i j) (p ⋄ x) (a ⋄ x ⋄ iter a b (j+1))) : Acts i j p := by
  cases t with
  | first f => exact (applied (switch (left (f X) _) (path s))).elim
  | keep f => exact .first (fun x => (e x).trans (f _ _))
  | cancel f => exact (applied (switch (f X (iter a b j)) (path s))).elim
  | reverse f => exact (again f ha hb v (path s)).elim

theorem visible (e : End (d i j) (stack (p ⋄ X) l) n)
    (hp : old p) (v : Every old l) : Acts i j p := by
  induction n using Nat.strongRecOn generalizing p l with
  | ind n ih =>
    rcases classify (d i j) p with ⟨_,_,m⟩ | ⟨_,m⟩ | a
    · exact (inert m e).elim
    · obtain ⟨k,rfl,t⟩ := drop (Step.left m) e
      exact back (SingleLive.equation m) (ih k (Nat.lt_succ_self _) t (step_old m hp) v)
    cases a with
    | k => exact .keep (fun _ _ => k_two _ _)
    | k1 =>
      obtain ⟨_,_,r⟩ := drop Step.k e
      exact (none_old (path r) hp.2 v).elim
    | u =>
      cases i with
      | true => exact .reverse (fun x y z => SingleLive.equation (stepB j y x z))
      | false =>
        cases l with
        | nil => exact (short .u1 e).elim
        | cons y l =>
          cases l with
          | nil => exact (short .u2 e).elim
          | cons z l =>
            obtain ⟨_,_,r⟩ := drop (l := l) (stepA j X y z) e
            exact (applied (q := z) (l := iter X y (j+1) :: l) (path r)).elim
    | @u1 a =>
      cases l with
      | nil => exact (short .u2 e).elim
      | cons y l =>
        cases i with
        | true =>
          obtain ⟨_,_,r⟩ := drop (l := l) (stepB j X a y) e
          exact (applied (q := y) (l := iter X a (j+1) :: l) (path r)).elim
        | false =>
          obtain ⟨_,rfl,r⟩ := drop (l := l) (stepA j a X y) e
          obtain ⟨hy,hl⟩ := pop v
          have t : Store (a ⋄ X) (a ⋄ y ⋄ iter a X (j+1)) :=
            .ap (.plain ⟨hp.2,hy⟩) (store_iter hp.2 j)
          obtain ⟨xs,k,vs,le,st⟩ := extract r (apply_old t hl)
          exact front (ih k (Nat.lt_succ_of_le le) st hp.2 vs) hl y hy r
    | @u2 a b =>
      cases i with
      | false =>
        obtain ⟨k,rfl,r⟩ := drop (stepA j a b X) e
        have w := push (iter_old hp.1.2 hp.2 (j+1)) v
        have t := ih k (Nat.lt_succ_self _) (p := a) (l := iter a b (j+1)::l) r hp.1.2 w
        exact two hp.1.2 hp.2 v t r (fun x => SingleLive.equation (stepA j a b x))
      | true =>
        obtain ⟨k,rfl,r⟩ := drop (stepB j b a X) e
        have w := push (iter_old hp.2 hp.1.2 (j+1)) v
        have t := ih k (Nat.lt_succ_self _) (p := b) (l := iter b a (j+1)::l) r hp.2 w
        exact two hp.2 hp.1.2 v t r (fun x => SingleLive.equation (stepB j b a x))

theorem blocked (i : Bool) (j : Nat) : ¬ Complete (basis (d i j)) := by
  intro h
  obtain ⟨p,o,req⟩ := need h
  have hf : old F := fun h => nomatch h
  obtain ⟨_,s⟩ := count (req F F)
  have a := visible (l := [F,F]) s o (push hf (push hf (nil _)))
  have e := eqn (req F F)
  cases a with
  | first t =>
    exact applied (l := [F]) (q := F) (bare ((left (left (t X) F) F).symm.trans e))
  | keep t => exact applied (l := []) (q := F) (bare ((left (t X F) F).symm.trans e))
  | cancel t =>
    exact applied (l := [F]) (q := F)
      (bare ((left (t X F) F).symm.trans (eqn (req (p ⋄ F) F))))
  | reverse t =>
    have f := bare (p := F ⋄ F ⋄ iter F X (j+1)) ((t X F F).symm.trans e)
    cases f with
    | more m _ => exact SingleProbe.neutral_stuck (.arg (.arg .base)) m

theorem base (i : Bool) : ¬ Complete (basis (SingleFour.diagonal i)) := blocked i 0

end FrontierResearch.SingleDiagonal

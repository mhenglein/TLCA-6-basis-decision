import FrontierResearch.HaltFresh

/-! A closed normal marker lets us turn the equations on fresh names
into directed reductions. Substitution then permits arbitrary operands. -/
namespace FrontierResearch.HaltLaw
open T Parallel Head Cancel Diagonal HaltFresh
open TriadRows (Env)
open PackedMachine (start mark)
open HaltCost (Strict)

def cap (n : Nat) : T n := lam (lam (lam (lam k)))
def opK (σ : Env) (n : Nat) := start k (G σ n) 0 (G σ n)
def opS (σ : Env) (n : Nat) := start k (G σ n) 2 (G σ n)

theorem cap_mark : Conv (mark (k : T n)) (cap n) := by
  have h₁ : Conv (k ⬝ k : T n) (lam k) := k_one _
  have h₂ : Conv (k ⬝ (k ⬝ k) : T n) (lam (lam k)) :=
    (Conv.ap (.refl k) h₁).trans (k_one _)
  have h₃ : Conv (k ⬝ (k ⬝ (k ⬝ k)) : T n) (lam (lam (lam k))) :=
    (Conv.ap (.refl k) h₂).trans (k_one _)
  exact (Conv.ap (.refl k) h₃).trans (k_one _)

theorem cap_normal : Normal (cap n) :=
  bind (bind (bind (bind (bind (bind (name _))))))

theorem normal_apply {f a : T n} (p : Normal f) (q : Normal a)
    (non : ∀ b, f ≠ lam b) : Normal (f ⬝ a) := by
  intro t h
  cases h with
  | ap s t => rw [p s,q t]
  | beta => exact (non _ rfl).elim

theorem pair_normal {a b : T n} (i : V n) (p : Normal a) (q : Normal b) :
    Normal (var i ⬝ a ⬝ b) :=
  normal_apply (normal_apply (name _) p (by intro _ h; cases h)) q (by intro _ h; cases h)

theorem target_normal (i j l : V n) :
    Normal (var i ⬝ var l ⬝ cap n ⬝ (var j ⬝ var l ⬝ cap n) ⬝ cap n) :=
  normal_apply (normal_apply (pair_normal i (name _) cap_normal)
    (pair_normal j (name _) cap_normal) (by intro _ h; cases h))
      cap_normal (by intro _ h; cases h)

theorem laws {σ : Env} (ek : Conv (σ TriadRows.e) K.term)
    (eq : Conv (PackedProbe.generic σ) PackedMachine.body.term) :
    Laws (opK σ n) (opS σ n) (cap n) := by
  have a := PackedMachine.laws (fun x y => k_two x y) (implements (n := n) ek eq)
  have c := cap_mark (n := n)
  constructor
  · intro x y
    have p : Conv (opK σ n ⬝ x ⬝ cap n ⬝ y ⬝ cap n)
        (opK σ n ⬝ x ⬝ mark k ⬝ y ⬝ mark k) :=
      .ap (.ap (.ap (.refl _) c.symm) (.refl _)) c.symm
    exact p.trans (a.1 x y)
  · intro f g x
    have q : Conv (opS σ n ⬝ f ⬝ cap n ⬝ g ⬝ cap n ⬝ x ⬝ cap n)
        (opS σ n ⬝ f ⬝ mark k ⬝ g ⬝ mark k ⬝ x ⬝ mark k) :=
      .ap (.ap (.ap (.ap (.ap (.refl _) c.symm) (.refl _)) c.symm) (.refl _)) c.symm
    exact (q.trans (a.2 f g x)).trans
      (.ap (.ap (.ap (.refl _) c) (.ap (.refl _) c)) c)

abbrev i : V 3 := some (some none)
abbrev j : V 3 := some none
abbrev x : V 3 := none

def StrictLaws (p q h : T n) :=
  (∀ a b, Steps (p ⬝ a ⬝ h ⬝ b ⬝ h) a) ∧
  (∀ a b c, Strict (q ⬝ a ⬝ h ⬝ b ⬝ h ⬝ c ⬝ h) (a ⬝ c ⬝ h ⬝ (b ⬝ c ⬝ h) ⬝ h))

theorem sub_steps {a b : T m} (p : Steps a b) (ρ : V m → T n) :
    Steps (sub ρ a) (sub ρ b) := by
  induction p with
  | refl => exact .refl _
  | more p _ ih => exact .more (p.substitute (fun _ => .refl _)) ih

theorem sub_strict {a b : T m} (p : Strict a b) (ρ : V m → T n) :
    Strict (sub ρ a) (sub ρ b) := by
  obtain ⟨_,h,g⟩ := p
  exact ⟨_,h.substitute ρ,sub_steps g ρ⟩

theorem sub_op (σ : Env) (ρ : V m → T n) (l : Nat) :
    sub ρ (start k (G σ m) l (G σ m)) = start k (G σ n) l (G σ n) := by
  have t (d : Nat) : sub ρ (RankMachine.tag T.ap k d) = RankMachine.tag T.ap k d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [RankMachine.tag,sub,ih]; rfl
  have e : sub ρ (G σ m) = G σ n := by
    unfold G
    erw [sub_sub]
    congr 1
    funext i
    exact Empty.elim i
  simp only [start,PackedMachine.state,PackedMachine.stage,PackedMachine.twice,sub,e,t]
  rfl

theorem excess {t a b c d e : T n} {i : V n} (h : Spine i (t ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e) 4) :
    False := by
  cases h with
  | push h =>
    cases h with
    | push h =>
      cases h with
      | push h =>
        cases h with
        | push h => cases h

theorem strict {σ : Env} (h : Laws (opK σ 3) (opS σ 3) (cap 3)) :
    StrictLaws (opK σ 1) (opS σ 1) (cap 1) := by
  constructor
  · intro a b
    have p := sub_steps (direct (name i) (h.1 (var i) (var j))) (PackedSwitch.slots a b a)
    unfold marked opK at p
    simp only [sub,sub_op] at p
    exact p
  · intro a b c
    let t := opS σ 3 ⬝ var i ⬝ cap 3 ⬝ var j ⬝ cap 3 ⬝ var x ⬝ cap 3
    let v := var i ⬝ var x ⬝ cap 3 ⬝ (var j ⬝ var x ⬝ cap 3) ⬝ cap 3
    have q : Conv t v := h.2 (var i) (var j) (var x)
    have r : Strict t v := by
      obtain ⟨u,p,s⟩ := expose q (show Spine i v 4 from .push (.push (.push (.push .base))))
      cases p with
      | refl => exact (excess s).elim
      | more m _ =>
        exact ⟨_,m,direct (target_normal i j x)
          ((steps_conv (.more m.step (.refl _))).symm.trans q)⟩
    have e := sub_strict r (PackedSwitch.slots a b c)
    unfold t v opS at e
    simp only [sub,sub_op] at e
    exact e

end FrontierResearch.HaltLaw

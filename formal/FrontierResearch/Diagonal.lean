import FrontierResearch.Counts

/-!
  A small equational presentation of combinatory logic and the diagonal
  needed by the interpreter proposal.  The marked application is `u v H`.
  The development deliberately separates the ordinary CL equations from
  their interpretation in the beta theory of `T`.
-/
namespace FrontierResearch.Diagonal

open FrontierResearch
open FrontierResearch.Counts

inductive CL where
  | k
  | s
  | ap (f a : CL)
deriving DecidableEq, Repr

def marked (H a b : T 1) : T 1 := a ⬝ b ⬝ H

def eval (K' S' H : T 1) : CL → T 1
  | .k => K'
  | .s => S'
  | .ap f a => marked H (eval K' S' H f) (eval K' S' H a)

def Laws (K' S' H : T 1) : Prop :=
  (∀ a b, Conv (marked H (marked H K' a) b) a) ∧
  (∀ f g x,
    Conv (marked H (marked H (marked H S' f) g) x)
      (marked H (marked H f x) (marked H g x)))

inductive Eqv : CL → CL → Prop
  | refl (m : CL) : Eqv m m
  | symm {m n : CL} : Eqv m n → Eqv n m
  | trans {m n p : CL} : Eqv m n → Eqv n p → Eqv m p
  | ap {f f' a a' : CL} : Eqv f f' → Eqv a a' →
      Eqv (CL.ap f a) (CL.ap f' a')
  | k_rule (x y : CL) : Eqv (CL.ap (CL.ap .k x) y) x
  | s_rule (f g x : CL) :
      Eqv (CL.ap (CL.ap (CL.ap .s f) g) x)
        (CL.ap (CL.ap f x) (CL.ap g x))

theorem Eqv.app_right {f f' : CL} (h : Eqv f f') (a : CL) :
    Eqv (CL.ap f a) (CL.ap f' a) :=
  .ap h (.refl _)

theorem Eqv.app2 {f f' : CL} (h : Eqv f f') (a b : CL) :
    Eqv (CL.ap (CL.ap f a) b) (CL.ap (CL.ap f' a) b) :=
  .ap (.ap h (.refl _)) (.refl _)

theorem Eqv.app3 {f f' : CL} (h : Eqv f f') (a b c : CL) :
    Eqv (CL.ap (CL.ap (CL.ap f a) b) c)
      (CL.ap (CL.ap (CL.ap f' a) b) c) :=
  .ap (.ap (.ap h (.refl _)) (.refl _)) (.refl _)

theorem eval_eqv {K' S' H : T 1} (laws : Laws K' S' H) :
    ∀ {m n : CL}, Eqv m n → Conv (eval K' S' H m) (eval K' S' H n) := by
  intro m n h
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | ap _ _ ih₁ ih₂ =>
      exact .ap (.ap ih₁ ih₂) (.refl _)
  | k_rule x y =>
      simpa [eval, marked] using laws.1 (eval K' S' H x) (eval K' S' H y)
  | s_rule f g x =>
      simpa [eval, marked] using laws.2
        (eval K' S' H f) (eval K' S' H g) (eval K' S' H x)

def clI : CL := .ap (.ap .s .k) .k

/-
  `clB` is the compact SK representative `S (K S) K` of the B combinator.
  Abramsky introduces B by bracket abstraction from
  `λ x y z, x (y z)`.  The diagonal only uses that defining equation, so
  replacing this representative by any bracket-abstraction representative
  with the same CL equation gives the same two numeral laws below.
-/
def clB : CL := .ap (.ap .s (.ap .k .s)) .k

def numeral : Nat → CL
  | 0 => .ap .k clI
  | n+1 => .ap (.ap .s clB) (numeral n)

theorem Conv.marked_left {H a b : T 1} (h : Conv a b) (c : T 1) :
    Conv (marked H a c) (marked H b c) := by
  exact .ap (.ap h (.refl _)) (.refl _)

theorem Conv.marked_right {H a b c : T 1} (h : Conv b c) :
    Conv (marked H a b) (marked H a c) := by
  exact .ap (.ap (.refl _) h) (.refl _)

theorem eval_i_law {K' S' H : T 1} (laws : Laws K' S' H) (x : T 1) :
    Conv (marked H (eval K' S' H clI) x) x := by
  have hs := laws.2 K' K' x
  have hk := laws.1 x (marked H K' x)
  simpa [clI, eval, marked] using hs.trans hk

theorem eval_b_law {K' S' H : T 1} (laws : Laws K' S' H)
    (a b c : T 1) :
    Conv
      (marked H (marked H (marked H (eval K' S' H clB) a) b) c)
      (marked H a (marked H b c)) := by
  let y : T 1 := marked H K' a
  let x : T 1 := marked H (marked H K' S') a
  have h₁ := laws.2 (marked H K' S') K' a
  have h₁' := Conv.marked_left (H:=H)
    (Conv.marked_left (H:=H) h₁ b) c
  have h₂ := laws.1 S' a
  have h₂' := Conv.marked_left (H:=H)
    (Conv.marked_left (H:=H)
      (Conv.marked_left (H:=H) h₂ y) b) c
  have h₃ := laws.2 y b c
  have h₄ := laws.1 a c
  have h₄' := Conv.marked_left (H:=H) h₄ (marked H b c)
  exact (by
    simpa [clB, eval, marked, x, y] using
      h₁'.trans (h₂'.trans (h₃.trans h₄')))

theorem eval_num_zero_law {K' S' H : T 1} (laws : Laws K' S' H)
    (a b : T 1) :
    Conv (marked H (marked H (eval K' S' H (numeral 0)) a) b) b := by
  have h₁ := laws.1 (eval K' S' H clI) a
  have h₁' := Conv.marked_left (H:=H) h₁ b
  have h₂ := eval_i_law laws b
  simpa [numeral, eval, marked] using h₁'.trans h₂

theorem eval_num_one_law {K' S' H : T 1} (laws : Laws K' S' H)
    (a b : T 1) :
    Conv (marked H (marked H (eval K' S' H (numeral 1)) a) b)
      (marked H a b) := by
  have h₁ := laws.2 (eval K' S' H clB) (eval K' S' H (numeral 0)) a
  have h₁' := Conv.marked_left (H:=H) h₁ b
  have h₂ := eval_b_law laws a (marked H (eval K' S' H (numeral 0)) a) b
  have h₃ := eval_num_zero_law laws a b
  have h₃' := Conv.marked_right (H:=H) (a:=a) h₃
  simpa [numeral, eval, marked] using h₁'.trans (h₂.trans h₃')

theorem no_z_application (H : T 1) :
    ¬ Conv (marked H Counts.z Counts.z) Counts.z := by
  intro h
  have path := Head.expose_name h
  have spine : Head.Spine (n := 1) none (marked H Counts.z Counts.z) 2 := by
    unfold marked
    exact .push (.push .base)
  have hne : (2 : Nat) ≠ 0 := by decide
  exact hne (spine.bare path).1

theorem program_zero {K' S' H : T 1} (laws : Laws K' S' H)
    {M : CL} (hM : Eqv M (numeral 0)) :
    Conv (eval K' S' H (.ap M .k) ⬝ Counts.z ⬝ H) Counts.z := by
  have hm := eval_eqv laws hM
  have hm' := Conv.marked_left (H:=H)
    (Conv.marked_left (H:=H) hm K') Counts.z
  have hn := eval_num_zero_law laws K' Counts.z
  simpa [eval, marked] using hm'.trans hn

theorem program_one_not {K' S' H : T 1} (laws : Laws K' S' H)
    {M : CL} (hM : Eqv M (numeral 1)) :
    ¬ Conv (eval K' S' H (.ap M .k) ⬝ Counts.z ⬝ H) Counts.z := by
  intro hp
  have hm := eval_eqv laws hM
  have hm' := Conv.marked_left (H:=H)
    (Conv.marked_left (H:=H) hm K') Counts.z
  have hn := eval_num_one_law laws K' Counts.z
  have hz : Conv Counts.z (marked H K' Counts.z) :=
    hp.symm.trans (hm'.trans hn)
  have hzz := Conv.marked_left (H:=H) hz Counts.z
  have hk := laws.1 Counts.z Counts.z
  have bad : Conv (marked H Counts.z Counts.z) Counts.z := hzz.trans hk
  exact no_z_application H bad

theorem cl_i (x : CL) : Eqv (CL.ap clI x) x := by
  exact Eqv.trans (Eqv.s_rule .k .k x) (Eqv.k_rule x (.ap .k x))

theorem cl_b (f g x : CL) :
    Eqv (.ap (.ap (.ap clB f) g) x) (.ap f (.ap g x)) := by
  unfold clB
  have h₁ := Eqv.app2 (Eqv.s_rule (.ap .k .s) .k f) g x
  have h₂ := Eqv.app2 (Eqv.app_right (Eqv.k_rule .s f) (.ap .k f)) g x
  have h₃ := Eqv.s_rule (.ap .k f) g x
  have h₄ := Eqv.app_right (Eqv.k_rule f x) (.ap g x)
  exact Eqv.trans h₁ (Eqv.trans h₂ (Eqv.trans h₃ h₄))

theorem numeral_zero (f x : CL) :
    Eqv (.ap (.ap (numeral 0) f) x) x := by
  have h₁ := Eqv.app_right (Eqv.k_rule clI f) x
  exact Eqv.trans h₁ (cl_i x)

theorem numeral_one (f x : CL) :
    Eqv (.ap (.ap (numeral 1) f) x) (.ap f x) := by
  have h₁ := Eqv.app_right (Eqv.s_rule clB (numeral 0) f) x
  have h₂ := cl_b f (.ap (numeral 0) f) x
  have h₃ := Eqv.ap (Eqv.refl f) (numeral_zero f x)
  simpa [numeral] using Eqv.trans h₁ (Eqv.trans h₂ h₃)

/- A primitive pairing and its inverse, used only to exhibit an effective
   enumeration of finite CL trees.  The recursion peels the low binary bits.
-/
def pair : Nat → Nat → Nat
  | 0, b => 2 * b
  | a+1, b => 2 * pair a b + 1

def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n+1 =>
      if (n+1) % 2 = 0 then
        (0, (n+1) / 2)
      else
        let q := unpair ((n+1) / 2)
        (q.1 + 1, q.2)
termination_by n => n
decreasing_by omega

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  induction a with
  | zero =>
      cases b with
      | zero => simp [pair, unpair]
      | succ b =>
          change unpair (2 * (b+1)) = (0, b+1)
          have hrewrite : 2 * (b+1) = (2*b+1)+1 := by omega
          rw [hrewrite]
          have hm : (2*b+2) % 2 = 0 := by omega
          have hd : (2*b+2) / 2 = b+1 := by
            apply Nat.div_eq_of_lt_le (k:=b+1) (n:=2) <;> omega
          simp [unpair, hm, hd]
  | succ a ih =>
      have hm : (2 * pair a b + 1) % 2 = 1 := by omega
      have hd : (2 * pair a b + 1) / 2 = pair a b := by
        apply Nat.div_eq_of_lt_le (k:=pair a b) (n:=2) <;> omega
      simp [pair, unpair, hm, hd, ih]

theorem unpair_fst_lt (n : Nat) : (unpair n).1 < n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [unpair]
      | succ n =>
          by_cases hEven : (n+1) % 2 = 0
          · simp [unpair, hEven]
          · simp [unpair, hEven]
            have hlt : (n+1) / 2 < n+1 := by omega
            have hsmall := ih ((n+1)/2) hlt
            omega

theorem unpair_snd_lt (n : Nat) : (unpair n).2 < n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [unpair]
      | succ n =>
          by_cases hEven : (n+1) % 2 = 0
          · simp [unpair, hEven]
            omega
          · simp [unpair, hEven]
            have hlt : (n+1) / 2 < n+1 := by omega
            have hsmall := ih ((n+1)/2) hlt
            omega

def decode : Nat → CL
  | 0 => .k
  | 1 => .s
  | n+2 =>
      let q := unpair n
      .ap (decode q.1) (decode q.2)
termination_by n => n
decreasing_by
  · exact Nat.lt_trans (unpair_fst_lt _) (by omega)
  · exact Nat.lt_trans (unpair_snd_lt _) (by omega)

def encode : CL → Nat
  | .k => 0
  | .s => 1
  | .ap f a => 2 + pair (encode f) (encode a)

theorem decode_encode : ∀ m : CL, decode (encode m) = m := by
  intro m
  induction m with
  | k => simp [encode, decode]
  | s => simp [encode, decode]
  | ap f a ihf iha =>
      change decode (2 + pair (encode f) (encode a)) = f.ap a
      rw [show 2 + pair (encode f) (encode a) =
        pair (encode f) (encode a) + 2 by omega]
      simp [decode, unpair_pair, ihf, iha]

theorem encode_surjective : Function.Surjective decode := by
  intro m
  exact ⟨encode m, decode_encode m⟩

def Separates (P : CL → Prop) : Prop :=
  (∀ {m}, Eqv m (numeral 0) → P m) ∧
  (∀ {m}, Eqv m (numeral 1) → ¬ P m)

def Represents (P : CL → Prop) (X : Nat → CL) (D : CL) : Prop :=
  (∀ e, P (.ap (X e) (numeral e)) →
    Eqv (.ap D (numeral e)) (numeral 1)) ∧
  (∀ e, ¬ P (.ap (X e) (numeral e)) →
    Eqv (.ap D (numeral e)) (numeral 0))

theorem no_representation {P : CL → Prop} (sep : Separates P)
    {X : Nat → CL} (surj : Function.Surjective X) :
    ∀ D : CL, ¬ Represents P X D := by
  intro D rep
  obtain ⟨e, rfl⟩ := surj D
  let m : CL := .ap (X e) (numeral e)
  have hn : ¬ P m := by
    intro hm
    exact (sep.2 (rep.1 e hm)) hm
  exact hn (sep.1 (rep.2 e hn))

theorem no_representation_on_code {P : CL → Prop} (sep : Separates P) :
    ∀ D : CL, ¬ Represents P decode D :=
  no_representation sep encode_surjective

end FrontierResearch.Diagonal

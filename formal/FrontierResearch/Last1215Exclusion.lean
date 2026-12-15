import FrontierResearch.Last1215Guard

/-! Close the induction on the number of whole head steps. Restriction
to activations through the selected occurrence is essential. Neither the
operator nor the stack is assumed closed. -/
namespace FrontierResearch.Last1215
open SingleTrace SingleFollow SingleFollowHead SingleTimeBase
open SingleArity (trans)
open SingleYield (ap)
open TriadRows (Row kr gr hole)

variable {c d f : Row} {a b z p q t x : Raw} {e r s : List Raw} {N n m : Nat}

open SingleStack (pureX)
open LastBlock (basis)

theorem onlyZ {i : V 3} (y : pureX d) (v : Walk c a b z d i e r n) : i = thd := by
  induction d generalizing e n with
  | leaf i =>
    cases v
    cases i with
    | none => rfl
    | some => contradiction
  | fork p q l h =>
    obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp y
    cases v with
    | left v => exact l u v
    | right _ v => exact h w v

theorem firstSlot (ih : IH (wrap d) N) (y : pureX d)
    (v : Walk (wrap d) a b z (wrap d) fst e r n) (act : On (wrap d) a r m) (l : n < N) :
    Bound (wrap d) .u a (b::z::e) r := by
  cases v with
  | right _ w => cases onlyZ (d := kRow) rfl w
  | left w =>
    cases w with
    | right _ w => cases onlyZ y w
    | left w =>
      cases w with
      | left w => cases w
      | right p w =>
        have h := (ih p (along w act) (by omega)).1
        cases w with
        | right _ w => cases w
        | left w =>
          cases w
          simp only [Bound,List.length_cons] at h ⊢
          exact ⟨by omega,by intro;omega,fun _ => .inl .done⟩

theorem secondSlot (y : pureX d)
    (v : Walk (wrap d) a b z (wrap d) snd e r n) :
    Bound (wrap d) (.u ⋄ a) b (z::e) r := by
  cases v with
  | right _ w => cases onlyZ (d := kRow) rfl w
  | left w =>
    cases w with
    | right _ w => cases onlyZ y w
    | left w =>
      cases w with
      | right _ w => cases w with
        | left w | right _ w => cases w
      | left w =>
        cases w
        simp only [Bound,List.length_cons]
        exact ⟨by omega,by intro;omega,by intro;omega⟩

theorem thirdSlot (ih : IH (wrap d) N) (s : Safe (wrap d) d)
    (v : Walk (wrap d) a b z (wrap d) thd e r n) (act : On (wrap d) z r m) (l : n < N) :
    Bound (wrap d) (.u ⋄ a ⋄ b) z e r := by
  cases v with
  | right p w =>
    have len := square ih w act (by omega)
    obtain ⟨le,kp,_⟩ := ih p (along w act) (by omega)
    exact ⟨by omega,by intro;omega, fun _ =>
      .inr (.inr (.more .u (ap (kp (by omega)) _)))⟩
  | left w =>
    cases w with
    | right p w =>
      obtain ⟨lo,eq⟩ := s ih w act (by omega)
      obtain ⟨le,kp,_⟩ := ih p (along w act) (by omega)
      rw [List.length_cons] at le kp
      refine ⟨by omega,by intro;omega,fun _ => .inr (.inr (.more .u ?_))⟩
      exact SingleArity.trans (peel (kp (by omega)) _ _) (eq (by omega))
    | left w =>
      cases w with
      | left w => cases w
      | right p w =>
        obtain ⟨le,kb,_⟩ := ih p (along w act) (by omega)
        simp only [List.length_cons] at le kb
        cases w with
        | left w => cases w
        | right q w =>
          cases w
          obtain ⟨lo,ka,_⟩ := ih q act (by omega)
          refine ⟨by omega,by intro;omega,fun eq => .inr (.inl ?_)⟩
          have pa : Path (wrap d) a .k := ka (by omega)
          have pb : Path (wrap d) b .k := kb (by omega)
          refine ⟨no_ap (no_ap noU (dead pa noK)) (dead pb noK),.more .u ?_⟩
          exact SingleArity.trans (ap (peel pb _ _) _) (peel pa _ _)

theorem allPasses (y : pureX d) (s : Safe (wrap d) d)
    (p₀ : Pass (wrap d) p t e r n) (act : On (wrap d) t r m) : Bound (wrap d) p t e r := by
  induction n using Nat.strongRecOn generalizing p t e r m with
  | ind n rec =>
    have ih : IH (wrap d) n := fun v h l => rec _ l v h
    cases p₀ with
    | step a u => exact earlier a (ih u act (by omega))
    | k => exact ⟨Nat.le_refl _,fun _ => .done,by simp⟩
    | u w => exact firstSlot ih y w act (by omega)
    | one w => exact secondSlot y w
    | two w => exact thirdSlot ih s w act (by omega)

theorem blocksTwo (y : pureX d) (s : Safe (wrap d) d)
    (v : Pass (wrap d) p X [F,F] [] n) : False := by
  have bad := (allPasses y s v (.hit rfl)).1
  simp at bad

theorem necessaryRaw {h : Nat} {j : Row} (switch : depth j ≤ h) (l : depth d ≤ h)
    (y : pureX (gated j d h)) (ok : Complete (basis (wrap (gated j d h)))) :
    ∃ a b z, Ready (wrap (gated j d h)) a b z ∧
      Path (wrap (gated j d h)) (run a b z d) .k := by
  obtain ⟨p,n,_,v⟩ := obstruction ok
  apply Classical.byContradiction
  intro bad
  exact blocksTwo y (safe switch l (fun a b z go kp => bad ⟨_,_,_,go,kp⟩)) v

end FrontierResearch.Last1215

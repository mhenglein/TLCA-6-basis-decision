import FrontierResearch.SingleFresh

/-! Specialize all but one or two of the fresh names. There is one
occurrence per selected name. The resulting templates are linear. -/
namespace FrontierResearch.SingleSelect
open T SingleWire SingleFresh SingleJoint
open TriadRows (Row)

variable {c : Row} {m n : Nat} {s : V m → Prop} {p : T m} {i j : V m}

theorem ap_eq {a b x y : T n} (f : a = b) (g : x = y) : a ⬝ x = b ⬝ y := by
  rw [f,g]

theorem fixed (h : Thin c s p) {σ : α → V m → T (n+1)}
    (e : ∀ v, s v → ∃ a, Old c a ∧ ∀ x, σ x v = a) :
    ∃ a, Old c a ∧ ∀ x, sub (σ x) p = a := by
  induction h with
  | name i => exact e i rfl
  | @atom r mem =>
    refine ⟨_,⟨_,.atom mem,RankOpen.closed _ n⟩,fun x => ?_⟩
    erw [Parallel.sub_sub]
    congr 1
    funext i
    cases i
  | ap _ _ _ a b =>
    obtain ⟨l,t,g⟩ := a (fun v h => e v (.inl h))
    obtain ⟨r,u,q⟩ := b (fun v h => e v (.inr h))
    exact ⟨_,old_ap t u,fun x => ap_eq (g x) (q x)⟩

theorem one (h : Thin c s p) (hi : s i) {σ : T (n+1) → V m → T (n+1)}
    (atI : ∀ x, σ x i = x)
    (others : ∀ v, s v → v ≠ i → ∃ a, Old c a ∧ ∀ x, σ x v = a) :
    Context c (fun x => sub (σ x) p) := by
  induction h with
  | name k =>
    subst k
    have e : (fun x => sub (σ x) (var i)) = fun x => x := funext atI
    rw [e]
    exact .hole
  | atom => contradiction
  | @ap a b l r p q dis g t =>
    simp only [sub]
    rcases hi with hi | hi
    · obtain ⟨w,hw,e⟩ := fixed (σ := σ) q
        (fun v h => others v (.inr h) (fun u => dis i hi (u ▸ h)))
      simp only [e]
      exact .right hw (g hi (fun v h => others v (.inl h)))
    · obtain ⟨w,hw,e⟩ := fixed (σ := σ) p
        (fun v h => others v (.inl h) (fun u => dis i (u ▸ h) hi))
      simp only [e]
      exact .left hw (t hi (fun v h => others v (.inr h)))

theorem agree (h : Thin c s p) {σ τ : V m → T n} (e : ∀ v, s v → σ v = τ v) :
    sub σ p = sub τ p := by
  induction h with
  | name i => exact e i rfl
  | atom =>
    erw [Parallel.sub_sub,Parallel.sub_sub]
    congr 1
    funext i
    cases i
  | ap _ _ _ x y =>
    exact ap_eq (x (fun v h => e v (.inl h))) (y (fun v h => e v (.inr h)))

def decidableV : (m : Nat) → DecidableEq (V m)
  | 0 => fun i => nomatch i
  | n+1 =>
    letI : DecidableEq (V n) := decidableV n
    inferInstanceAs (DecidableEq (Option (V n)))

theorem two (h : Thin c s p) (hi : s i) (hj : s j) (ne : i ≠ j)
    {σ : T (n+1) → T (n+1) → V m → T (n+1)}
    (atI : ∀ x y, σ x y i = x) (atJ : ∀ x y, σ x y j = y)
    (others : ∀ v, s v → v ≠ i → v ≠ j → ∀ x y, σ x y v = k) :
    Joint c (fun x y => sub (σ x y) p) := by
  letI := decidableV m
  induction h with
  | name l => exact (ne (hi.trans hj.symm)).elim
  | atom => contradiction
  | @ap a b l r p q dis g t =>
    simp only [sub]
    rcases hi with u | u <;> rcases hj with v | v
    · obtain ⟨w,hw,e⟩ := fixed (σ := fun z : T (n+1) × T (n+1) => σ z.1 z.2) q
        (fun d h => ⟨_,old_k _,fun z => others d (.inr h)
          (fun m => dis i u (m ▸ h)) (fun m => dis j v (m ▸ h)) _ _⟩)
      have eq (x y) := e (x,y)
      simp only [eq]
      exact around (.right hw .hole) (g u v (fun d h => others d (.inl h)))
    · have m : ∀ x y, sub (σ x y) a = sub (σ x k) a := by
        intro x y
        apply SingleSelect.agree p
        intro d h
        by_cases eq : d = i
        · subst d; rw [atI,atI]
        · have o := others d (.inl h) eq (fun z => dis j (z ▸ h) v)
          rw [o,o]
      have r : ∀ x y, sub (σ x y) b = sub (σ k y) b := by
        intro x y
        apply SingleSelect.agree q
        intro d h
        by_cases eq : d = j
        · subst d; rw [atJ,atJ]
        · have o := others d (.inr h) (fun z => dis i u (z ▸ h)) eq
          rw [o,o]
      have a' := one p u (σ := fun x => σ x k) (fun x => atI x _)
        (fun d h ne => ⟨_,old_k _,fun x => others d (.inl h) ne (fun z => dis j (z ▸ h) v) _ _⟩)
      have b' := one q v (σ := σ k) (atJ k)
        (fun d h ne => ⟨_,old_k _,fun x => others d (.inr h) (fun z => dis i u (z ▸ h)) ne _ _⟩)
      have eq : (fun x y => sub (σ x y) a ⬝ sub (σ x y) b) =
          (fun x y => sub (σ x k) a ⬝ sub (σ k y) b) :=
        funext fun x => funext fun y => ap_eq (m x y) (r x y)
      rw [eq]
      exact Joint.lr Context.hole a' b'
    · have m : ∀ x y, sub (σ x y) a = sub (σ k y) a := by
        intro x y
        apply SingleSelect.agree p
        intro d h
        by_cases eq : d = j
        · subst d; rw [atJ,atJ]
        · have o := others d (.inl h) (fun z => dis i (z ▸ h) u) eq
          rw [o,o]
      have r : ∀ x y, sub (σ x y) b = sub (σ x k) b := by
        intro x y
        apply SingleSelect.agree q
        intro d h
        by_cases eq : d = i
        · subst d; rw [atI,atI]
        · have o := others d (.inr h) eq (fun z => dis j v (z ▸ h))
          rw [o,o]
      have a' := one p v (σ := σ k) (atJ k)
        (fun d h ne => ⟨_,old_k _,fun x => others d (.inl h) (fun z => dis i (z ▸ h) u) ne _ _⟩)
      have b' := one q u (σ := fun x => σ x k) (fun x => atI x _)
        (fun d h ne => ⟨_,old_k _,fun x => others d (.inr h) ne (fun z => dis j v (z ▸ h)) _ _⟩)
      have eq : (fun x y => sub (σ x y) a ⬝ sub (σ x y) b) =
          (fun x y => sub (σ k y) a ⬝ sub (σ x k) b) :=
        funext fun x => funext fun y => ap_eq (m x y) (r x y)
      rw [eq]
      exact Joint.rl Context.hole a' b'
    · obtain ⟨w,hw,e⟩ := fixed (σ := fun z : T (n+1) × T (n+1) => σ z.1 z.2) p
        (fun d h => ⟨_,old_k _,fun z => others d (.inl h)
          (fun m => dis i (m ▸ h) u) (fun m => dis j (m ▸ h) v) _ _⟩)
      have eq (x y) := e (x,y)
      simp only [eq]
      exact around (.left hw .hole) (t u v (fun d h => others d (.inr h)))

end FrontierResearch.SingleSelect

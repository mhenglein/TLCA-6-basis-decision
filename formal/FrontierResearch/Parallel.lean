import FrontierResearch

/-! Parallel reduction for the syntax of the two-target criterion.
The common-reduct argument follows the parallel proof of Church-Rosser.
-/
namespace FrontierResearch.Parallel
open T

theorem ren_ren (t : T m) (r : V m → V n) (s : V n → V j) :
    ren s (ren r t) = ren (fun i => s (r i)) t := by
  induction t generalizing n j with
  | var => rfl
  | ap _ _ h g => rw [ren, ren, ren, h, g]
  | lam b h =>
    have e : (fun i => up s (up r i)) = up (fun i => s (r i)) := by
      funext i
      cases i <;> rfl
    rw [ren, ren, ren, h, e]

theorem sub_ren (t : T m) (r : V m → V n) (s : V n → T j) :
    sub s (ren r t) = sub (fun i => s (r i)) t := by
  induction t generalizing n j with
  | var => rfl
  | ap _ _ h g => rw [ren, sub, sub, h, g]
  | lam b h =>
    have e : (fun i => liftSub s (up r i)) = liftSub (fun i => s (r i)) := by
      funext i
      cases i <;> rfl
    rw [ren, sub, sub, h, e]

theorem ren_sub (t : T m) (r : V m → T n) (s : V n → V j) :
    ren s (sub r t) = sub (fun i => ren s (r i)) t := by
  induction t generalizing n j with
  | var => rfl
  | ap _ _ h g => rw [sub, ren, sub, h, g]
  | lam b h =>
    have e : (fun i => ren (up s) (liftSub r i)) = liftSub (fun i => ren s (r i)) := by
      funext i
      cases i with
      | none => rfl
      | some i =>
        change ren (up s) (wk (r i)) = wk (ren s (r i))
        unfold wk
        erw [ren_ren, ren_ren]
        rfl
    rw [sub, ren, sub, h, e]

theorem sub_sub (t : T m) (r : V m → T n) (s : V n → T j) :
    sub s (sub r t) = sub (fun i => sub s (r i)) t := by
  induction t generalizing n j with
  | var => rfl
  | ap _ _ h g => rw [sub, sub, sub, h, g]
  | lam b h =>
    have e : (fun i => sub (liftSub s) (liftSub r i)) = liftSub (fun i => sub s (r i)) := by
      funext i
      cases i with
      | none => rfl
      | some i =>
        change sub (liftSub s) (wk (r i)) = wk (sub s (r i))
        unfold wk
        erw [sub_ren, ren_sub]
        rfl
    rw [sub, sub, sub, h, e]

def plug (b : T (n+1)) (a : T n) := sub (cons a (@var n)) b

theorem plug_sub (b : T (m+1)) (a : T n) (σ : V m → T n) :
    plug (sub (liftSub σ) b) a = sub (cons a σ) b := by
  unfold plug
  rw [sub_sub]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i =>
    change sub (cons a (@var n)) (wk (σ i)) = σ i
    unfold wk
    erw [sub_ren]
    exact (sub_renaming (σ i) id).trans (ren_id _)

theorem sub_plug (b : T (m+1)) (a : T m) (σ : V m → T n) :
    sub σ (plug b a) = plug (sub (liftSub σ) b) (sub σ a) := by
  rw [plug_sub, plug, sub_sub]
  congr 1
  funext i
  cases i <;> rfl

theorem ren_plug (b : T (m+1)) (a : T m) (ρ : V m → V n) :
    ren ρ (plug b a) = plug (ren (up ρ) b) (ren ρ a) := by
  have e : liftSub (fun i => var (ρ i)) = fun j => var (up ρ j) := by
    funext j
    cases j <;> rfl
  rw [← sub_renaming _ ρ, sub_plug, e, sub_renaming, sub_renaming]

inductive Step : {n : Nat} → T n → T n → Prop
  | name (i : V n) : Step (var i) (var i)
  | ap {a a' b b' : T n} : Step a a' → Step b b' → Step (a ⬝ b) (a' ⬝ b')
  | lam {a a' : T (n+1)} : Step a a' → Step (.lam a) (.lam a')
  | beta {b b' : T (n+1)} {a a' : T n} :
      Step b b' → Step a a' → Step (.lam b ⬝ a) (plug b' a')

theorem Step.refl (t : T n) : Step t t := by
  induction t with
  | var i => exact .name i
  | ap _ _ h g => exact .ap h g
  | lam _ h => exact .lam h

theorem Step.rename {a b : T m} (h : Step a b) (ρ : V m → V n) :
    Step (ren ρ a) (ren ρ b) := by
  induction h generalizing n with
  | name => exact .name _
  | ap _ _ f g => exact .ap (f ρ) (g ρ)
  | lam _ f => exact .lam (f (up ρ))
  | beta _ _ f g =>
    rw [ren_plug]
    exact .beta (f (up ρ)) (g ρ)

theorem lift_step {σ τ : V m → T n} (e : ∀ i, Step (σ i) (τ i)) :
    ∀ i, Step (liftSub σ i) (liftSub τ i) := by
  intro i
  cases i with
  | none => exact .name _
  | some i => exact (e i).rename (n := n+1) some

theorem Step.substitute {a b : T m} (h : Step a b)
    {σ τ : V m → T n} (e : ∀ i, Step (σ i) (τ i)) : Step (sub σ a) (sub τ b) := by
  induction h generalizing n with
  | name i => exact e i
  | ap _ _ f g => exact .ap (f e) (g e)
  | lam _ f => exact .lam (f (lift_step e))
  | beta _ _ f g =>
    rw [sub_plug]
    exact .beta (f (lift_step e)) (g e)

theorem Step.plug {b b' : T (n+1)} {a a' : T n} (f : Step b b') (g : Step a a') :
    Step (Parallel.plug b a) (Parallel.plug b' a') := by
  apply f.substitute
  intro i
  cases i with
  | none => exact g
  | some i => exact .name i

/-- Contract all redexes already present, including those under lambdas. -/
def dev : T n → T n
  | var i => var i
  | lam b => lam (dev b)
  | ap f a =>
    match f, dev f with
    | lam _, lam b => plug b (dev a)
    | _, g => g ⬝ dev a

theorem Step.triangle {t u : T n} (h : Step t u) : Step u (dev t) := by
  induction h with
  | name i => exact .name i
  | lam _ ih => exact .lam ih
  | beta _ _ f a => exact f.plug a
  | @ap n f f' a a' hf _ ihf iha =>
    cases f with
    | var => exact .ap ihf iha
    | ap => exact .ap ihf iha
    | lam b =>
      cases hf with
      | lam h =>
        cases ihf with
        | lam g => exact .beta g iha

inductive Steps {n} : T n → T n → Prop
  | refl (t) : Steps t t
  | more {a b c} : Step a b → Steps b c → Steps a c

theorem Steps.trans {a b c : T n} (h : Steps a b) (g : Steps b c) : Steps a c := by
  induction h with
  | refl => exact g
  | more p _ ih => exact .more p (ih g)

theorem strip {a b c : T n} (h : Steps a b) (p : Step a c) :
    ∃ d, Steps c d ∧ Step b d := by
  induction h generalizing c with
  | refl => exact ⟨_, .refl _, p⟩
  | more q _ ih =>
    obtain ⟨_, s, t⟩ := ih q.triangle
    exact ⟨_, .more p.triangle s, t⟩

theorem confluence {a b c : T n} (h : Steps a b) (g : Steps a c) :
    ∃ d, Steps b d ∧ Steps c d := by
  induction h generalizing c with
  | refl => exact ⟨_, g, .refl _⟩
  | more p _ ih =>
    obtain ⟨_, s, t⟩ := strip g p
    obtain ⟨_, u, v⟩ := ih s
    exact ⟨_, u, .more t v⟩

theorem Steps.lift {a b : T n} (h : Steps a b) (f : T n → T m)
    (e : ∀ {x y}, Step x y → Step (f x) (f y)) : Steps (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | more p _ ih => exact .more (e p) ih

theorem Steps.app {a b c d : T n} (h : Steps a b) (g : Steps c d) :
    Steps (a ⬝ c) (b ⬝ d) :=
  (h.lift (· ⬝ c) (fun p => .ap p (.refl _))).trans
    (g.lift (b ⬝ ·) (fun p => .ap (.refl _) p))

/-- Every conversion has a common parallel reduct, including conversions
whose generators instantiate the older names by arbitrary terms. -/
theorem common {a b : T n} (h : Conv a b) : ∃ d, Steps a d ∧ Steps b d := by
  induction h with
  | refl => exact ⟨_, .refl _, .refl _⟩
  | symm _ ih =>
    obtain ⟨_, p, q⟩ := ih
    exact ⟨_, q, p⟩
  | trans _ _ ih ig =>
    obtain ⟨_, p, q⟩ := ih
    obtain ⟨_, r, s⟩ := ig
    obtain ⟨_, u, v⟩ := confluence q r
    exact ⟨_, p.trans u, s.trans v⟩
  | ap _ _ ih ig =>
    obtain ⟨_, p, q⟩ := ih
    obtain ⟨_, r, s⟩ := ig
    exact ⟨_, p.app r, q.app s⟩
  | lam _ ih =>
    obtain ⟨_, p, q⟩ := ih
    exact ⟨_, p.lift lam (fun h => .lam h), q.lift lam (fun h => .lam h)⟩
  | beta b a σ =>
    rw [← plug_sub]
    exact ⟨_, .more (.beta (.refl _) (.refl _)) (.refl _), .refl _⟩

end FrontierResearch.Parallel

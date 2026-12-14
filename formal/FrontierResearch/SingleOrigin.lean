import FrontierResearch.SingleSelect

/-! Invert a renaming at free heads. Each head in an affine observation
chooses a source variable, even if the renaming identifies many names. -/
namespace FrontierResearch.SingleOrigin
open T Head Cancel
open TriadRows (Row)

variable {m n : Nat} {p : T m} {r : V m → V n} {i : V n}

theorem source {k : Nat} (eq : Conv (ren r p) t) (hd : Spine i t k) :
    ∃ j q, r j = i ∧ Path p q ∧ Spine j q k := by
  rw [← sub_renaming] at eq
  obtain ⟨_,a,d⟩ := expose eq hd
  obtain ⟨q,j,l,e,v,u⟩ := trace a d
  have z : Spine (r j) (sub (fun i => var (r i)) q) (0+l) := v.substitute .base
  obtain ⟨c,b⟩ := same_spine z u d
  rw [Nat.zero_add] at b
  exact ⟨j,q,c,e,b ▸ v⟩

theorem unary (eq : Conv (ren r p) (var i ⬝ a)) :
    ∃ j q, r j = i ∧ Path p (var j ⬝ q) ∧ Conv (ren r q) a := by
  obtain ⟨j,z,b,e,h⟩ := source eq (.push .base)
  cases h with
  | @push f _ u g =>
    cases g
    refine ⟨_,_,b,e,?_⟩
    have v := conv_substitute (steps_conv e.steps) (fun i => var (r i))
    rw [sub_renaming,sub_renaming,ren,ren,b] at v
    exact conv_head_cancel (v.symm.trans eq)

theorem bare (eq : Conv (ren r p) (var i)) : ∃ j, r j = i ∧ Path p (var j) := by
  obtain ⟨j,z,b,e,h⟩ := source eq .base
  cases h
  exact ⟨_,b,e⟩

theorem inner {i : V 2} {r : V m → V 2} {p : T (m+1)}
    (eq : Conv (ren (up r) p) (var (some i) ⬝ a)) :
    ∃ j q, r j = i ∧ Path p (var (some j) ⬝ q) ∧ Conv (ren (up r) q) a := by
  obtain ⟨j,q,e,h,b⟩ := unary eq
  cases j with
  | none => contradiction
  | some j => exact ⟨j,q,Option.some.inj e,h,b⟩

theorem newest {r : V m → V 2} {p : T (m+1)}
    (eq : Conv (ren (up r) p) x) : Path p (var none) := by
  obtain ⟨j,e,h⟩ := bare eq
  cases j with
  | none => exact h
  | some => contradiction

theorem comp {r : V m → V 2}
    (eq : Conv (wk (ren r p) ⬝ x) target) :
    ∃ i j, i ≠ j ∧ Conv (wk p ⬝ var none)
      (var (some i) ⬝ (var (some j) ⬝ var none)) := by
  have e : ren (up r) (wk p) = wk (ren r p) := by
    unfold wk
    erw [Parallel.ren_ren,Parallel.ren_ren]
    rfl
  have h : Conv (ren (up r) (wk p ⬝ var none)) target := by rw [ren,e]; exact eq
  obtain ⟨i,q,t,b,d⟩ := inner h
  obtain ⟨j,u,v,k,l⟩ := inner d
  refine ⟨i,j,?_,(steps_conv b.steps).trans (.ap (.refl _) ?_)⟩
  · intro rfl
    cases t.symm.trans v
  · exact (steps_conv k.steps).trans (.ap (.refl _) (steps_conv (newest l).steps))

theorem turn {r : V m → V 2}
    (eq : Conv (wk (ren r p) ⬝ x) (x ⬝ f)) :
    ∃ i, Conv (wk p ⬝ var none) (var none ⬝ var (some i)) := by
  have e : ren (up r) (wk p) = wk (ren r p) := by
    unfold wk
    erw [Parallel.ren_ren,Parallel.ren_ren]
    rfl
  have h : Conv (ren (up r) (wk p ⬝ var none)) (x ⬝ f) := by rw [ren,e]; exact eq
  obtain ⟨j,q,t,b,d⟩ := unary h
  obtain ⟨i,v,k⟩ := bare d
  cases j with
  | some => contradiction
  | none =>
    cases i with
    | none => contradiction
    | some i => exact ⟨i,(steps_conv b.steps).trans (.ap (.refl _) (steps_conv k.steps))⟩

theorem open_first {i j : V m} {p : T m} {u : T (m+1)}
    (path : Path (wk p ⬝ var none) u) (sp : Spine (n := m+1) (some j) u 1)
    (eq : Conv (wk p ⬝ var none)
      (var (some j) ⬝ (var (some i) ⬝ var none))) :
    ∃ q, Conv p (lam q) := by
  generalize e : wk p ⬝ var none = a at path eq
  induction path generalizing p with
  | refl =>
    subst_vars
    generalize wk p = y at sp eq
    cases sp with
    | push h =>
      cases h
      have q := expose_name (conv_head_cancel eq).symm
      have d : Spine (n := m+1) (some i) (var (some i) ⬝ var (n := m+1) none) 1 := .push .base
      cases (d.bare q).1
  | more first rest ih =>
    subst_vars
    rcases cases_head p with ⟨z,b⟩ | ⟨b,rfl⟩ | ⟨v,_,h⟩
    · have v := b.substitute (n := m+1) (fun i => var (some i))
      erw [sub_renaming p (n := m+1) some,sub_renaming z (n := m+1) some] at v
      have t := first.unique (.left v)
      subst_vars
      have g := steps_conv (Path.more v (.refl _)).steps
      obtain ⟨w,hw⟩ := ih (p := z) sp rfl ((Conv.ap g (.refl _)).symm.trans eq)
      exact ⟨w,(steps_conv (Path.more b (.refl _)).steps).trans hw⟩
    · exact ⟨_,.refl _⟩
    · have d := h.substitute (n := m+1) (σ := fun i => var (some i)) (j := some v)
        (l := 0) .base
      erw [sub_renaming p (n := m+1) some] at d
      exact ((Spine.push d).stuck first).elim

theorem opens {i j : V m} {p : T m}
    (eq : Conv (wk p ⬝ var none) (var (some i) ⬝ (var (some j) ⬝ var none))) :
    ∃ q, Conv p (lam q) := by
  obtain ⟨_,u,h⟩ := expose eq (.push .base)
  exact open_first u h eq

end FrontierResearch.SingleOrigin

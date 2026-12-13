import FrontierResearch.Force

/-! The two-branch syntax used by the pair construction. -/
namespace FrontierResearch.PairBuild

open T Parallel

def sel (s p q : T n) := s ⬝ (s ⬝ p) ⬝ q ⬝ s

def nest (s p z : T n) : Nat → T n
  | 0 => z
  | n+1 => sel s p (nest s p z n)

def combined (s : T d) (p j : T (d+1)) :=
  sel (wk s) p
    (sub (cons (nest (wk s) p (var none) 7)
      (fun i => var (some i))) j)

def embed : V 4 → V 5
  | none => none
  | some none => some none
  | some (some none) => some (some none)
  | some (some (some none)) => some (some (some none))

abbrev oldest : V 5 := some (some (some (some none)))

def selBody (s p q : Body 6) : Body 6 :=
  .fork (.fork (.fork s (.fork s p)) q) s

def nestBody (s p z : Body 6) : Nat → Body 6
  | 0 => z
  | n+1 => selBody s p (nestBody s p z n)

def lifted (a : Body 5) : Body 6 :=
  Guard.put embed (.leaf none) a

def selected : Body 6 := .leaf (some oldest)

def body (r j : Body 5) : Body 6 :=
  let p := lifted r
  let d := nestBody selected p (.leaf none) 7
  selBody selected p (Guard.put embed d j)

theorem preserve_old (D : T (d+1)) (t : T d) :
    sub (cons D (fun i : V d => @var (d+1) (some i))) (wk t) = wk t := by
  unfold wk
  erw [sub_ren]
  exact sub_renaming (n := d+1) t (fun i : V d => some i)

theorem put_run (u : Body 6) (a : Body 5) (σ : V 5 → T d) :
    sub (liftSub σ) (Guard.put embed u a).term =
      sub (cons (sub (liftSub σ) u.term)
        (fun i => wk (σ (embed i)))) a.term := by
  induction a with
  | leaf i =>
    cases i <;> rfl
  | fork a b ha hb =>
    simp only [Guard.put, Body.term, sub]
    rw [ha, hb]

theorem put_lift (a : Body 5) (σ : V 5 → T d) :
    sub (liftSub σ) (lifted a).term =
      sub (liftSub (fun i : V 4 => σ (embed i))) a.term := by
  have h := put_run (.leaf none) a σ
  simp only [Body.term] at h
  have e :
      cons (sub (liftSub σ) (@var 6 none))
          (fun i : V 4 => wk (σ (embed i))) =
        liftSub (fun i : V 4 => σ (embed i)) := by
    funext i
    cases i <;> rfl
  rw [e] at h
  exact h

theorem put_composed (u : Body 6) (a : Body 5) (σ : V 5 → T d) :
    sub (liftSub σ) (Guard.put embed u a).term =
      sub (cons (sub (liftSub σ) u.term)
        (fun i : V d => @var (d+1) (some i)))
        (sub (liftSub (fun i : V 4 => σ (embed i))) a.term) := by
  rw [put_run]
  rw [sub_sub]
  apply congrArg (fun q : V 5 → T (d+1) => sub q a.term)
  funext i
  cases i with
  | none => rfl
  | some i =>
    change wk (σ (embed i)) =
      sub (cons (sub (liftSub σ) u.term)
        (fun j : V d => @var (d+1) (some j)))
        (wk (σ (embed i)))
    rw [preserve_old]

theorem sel_run (s p q : Body 6) (σ : V 5 → T d) :
    sub (liftSub σ) (selBody s p q).term =
      sel (sub (liftSub σ) s.term) (sub (liftSub σ) p.term)
        (sub (liftSub σ) q.term) := by
  rfl

theorem nest_run (s p z : Body 6) (σ : V 5 → T d) (n : Nat) :
    sub (liftSub σ) (nestBody s p z n).term =
      nest (sub (liftSub σ) s.term) (sub (liftSub σ) p.term)
        (sub (liftSub σ) z.term) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [nestBody, selBody, Body.term, sub, nest, ih]
    rw [sel]

theorem run (r j : Body 5) (σ : V 5 → T d) :
    sub (liftSub σ) (body r j).term =
      combined (σ oldest)
        (sub (liftSub (fun i => σ (embed i))) r.term)
        (sub (liftSub (fun i => σ (embed i))) j.term) := by
  let W : V 4 → T d := fun i => σ (embed i)
  let P : T (d+1) := sub (liftSub W) r.term
  let J : T (d+1) := sub (liftSub W) j.term
  let S : T (d+1) := wk (σ oldest)
  let D : T (d+1) := nest S P (var none) 7
  have hp : sub (liftSub σ) (lifted r).term = P := by
    exact put_lift r σ
  have hd : sub (liftSub σ)
      (nestBody selected (lifted r) (.leaf none) 7).term = D := by
    have h := nest_run selected (lifted r) (.leaf none) σ 7
    rw [show sub (liftSub σ) selected.term = S by rfl] at h
    rw [hp] at h
    exact h
  have hj : sub (liftSub σ) (Guard.put embed
      (nestBody selected (lifted r) (.leaf none) 7) j).term =
      sub (cons D (fun i : V d => @var (d+1) (some i))) J := by
    have h := put_composed
      (nestBody selected (lifted r) (.leaf none) 7) j σ
    rw [hd] at h
    simpa [D, J] using h
  dsimp [body]
  rw [sel_run]
  rw [show sub (liftSub σ) selected.term = S by rfl]
  rw [hp, hj]
  rfl


theorem sel_k (p q : T n) : Conv (sel (k : T n) p q) p := by
  unfold sel
  exact (Conv.ap (k_two (k ⬝ p) q) (.refl k)).trans (k_two p k)

theorem sel_kk (p q : T n) : Conv (sel (k ⬝ k) p q) q :=
  (Conv.ap (.ap (k_two k ((k ⬝ k) ⬝ p)) (.refl q)) (.refl _)).trans (k_two q _)

theorem nest_kk (p z : T n) : ∀ m, Conv (nest (k ⬝ k) p z m) z
  | 0 => .refl _
  | m+1 => (sel_kk p (nest (k ⬝ k) p z m)).trans (nest_kk p z m)

def early (u : T 0) : V 5 → T 4 := liftSub (liftSub (liftSub (liftSub (cons u (@var 0)))))

theorem intact (u : T 0) (r : Body 5) :
    sub (liftSub (fun i => early u (embed i))) r.term = r.term := by
  have e : liftSub (fun i => early u (embed i)) = (fun i : V 5 => var (id i)) := by
    funext i
    match i with
    | none | some none | some (some none) | some (some (some none))
    | some (some (some (some none))) => rfl
  rw [e,sub_renaming,ren_id]

theorem apply_first (r j : Body 5) (u : T 0) (t : Body 5)
    (works : Conv (combined (early u oldest) r.term j.term) t.term) :
    Conv (Rule.term ⟨6,body r j⟩ ⬝ u) (Rule.term ⟨5,t⟩) := by
  have b : Conv (sub (liftSub (early u)) (body r j).term) t.term := by
    rw [run, intact u r, intact u j]
    exact works
  exact (Cancel.beta_conv (b := lam (lam (lam (lam (lam (body r j).term)))))
    (a := u)).trans (.lam (.lam (.lam (.lam (.lam b)))))

theorem simulate (r j : Body 5) :
    Represents [⟨6, body r j⟩, K] (Rule.term ⟨5, r⟩) ∧
      Represents [⟨6, body r j⟩, K] (Rule.term ⟨5, j⟩) := by
  have u : Built [⟨6,body r j⟩,K] (Rule.term ⟨6,body r j⟩) := .atom (.head _)
  have h : Built [⟨6,body r j⟩,K] K.term := .atom (.tail _ (.head _))
  refine ⟨⟨_, .ap u h, apply_first r j K.term r (sel_k _ _)⟩,
    ⟨_, .ap u (.ap h h), apply_first r j (K.term ⬝ K.term) j ?_⟩⟩
  let d := nest (k ⬝ k) r.term (var none) 7
  have eq : Conv d (var none) := nest_kk _ _ _
  refine (sel_kk r.term (sub (cons d (fun i : V 4 => var (some i))) j.term)).trans ?_
  have e : sub (fun i : V 5 => var (id i)) j.term = j.term := by
    rw [sub_renaming,ren_id]
  have endeq : Conv (sub (fun i : V 5 => var (id i)) j.term) j.term := by rw [e]; exact .refl _
  refine (Force.body_ext j ?_).trans endeq
  intro i
  cases i with
  | none => exact eq
  | some => exact .refl _

end FrontierResearch.PairBuild

import FrontierResearch.SingleOpen

/-! One open affine test for K with any proper ternary duplicator.
Two names can occur freely in the tree and two are supplied afterwards. -/
namespace FrontierResearch.SingleTest
open T Consume SingleOpen
open LastBlock (basis)

abbrev x : T 4 := var none
abbrev y : T 4 := var (some none)
abbrev a : T 4 := var (some (some (some none)))
abbrev b : T 4 := var (some (some none))

def goal := a ⬝ x ⬝ (b ⬝ y)

def Test (c : TriadRows.Row) :=
  ∃ p : T 2, Tree (basis c) p ∧ Conv (wk (wk p) ⬝ y ⬝ x) goal

def call (p : T 2) (f g : T n) := sub (cons g (cons f Empty.elim)) p

variable {p : T 2} {f g : T n}

theorem call_tree (hp : Tree (basis c) p) (hf : Tree (basis c) f)
    (hg : Tree (basis c) g) : Tree (basis c) (call p f g) := by
  induction hp with
  | name i =>
    match i with
    | none => exact hg
    | some none => exact hf
  | @atom r e =>
    unfold call
    erw [Parallel.sub_sub]
    have eq : (fun i : V 0 => sub (m := 2) (cons g (cons f Empty.elim)) (Empty.elim i)) = Empty.elim := by
      funext i
      cases i
    rw [eq]
    exact .atom e
  | ap _ _ l r => exact .ap l r

theorem lift (p : T 2) (f g : T n) :
    wk (call p f g) = call p (wk f) (wk g) := by
  unfold wk call
  erw [Parallel.ren_sub]
  congr 1
  funext i
  match i with
  | none | some none => rfl

theorem act (e : Conv (wk (wk p) ⬝ y ⬝ x) goal) (f g u z : T n) :
    Conv (call p f g ⬝ u ⬝ z) (f ⬝ z ⬝ (g ⬝ u)) := by
  have t := Cancel.conv_substitute e (cons z (cons u (cons g (cons f Empty.elim))))
  change Conv (sub (cons z (cons u (cons g (cons f Empty.elim)))) (wk (wk p)) ⬝ u ⬝ z) _ at t
  unfold wk at t
  erw [Parallel.sub_ren,Parallel.sub_ren] at t
  exact t

def ident (p : T 2) : T n := call p k k ⬝ k

theorem identity (e : Conv (wk (wk p) ⬝ y ⬝ x) goal) (z : T n) :
    Conv (ident p ⬝ z) z := (act e k k k z).trans (k_two _ _)

theorem exchange (e : Conv (wk (wk p) ⬝ y ⬝ x) goal) (f z : T n) :
    Conv (call p (ident p) (k ⬝ f) ⬝ k ⬝ z) (z ⬝ f) :=
  (act e _ _ _ _).trans (.ap (identity e z) (k_two _ _))

theorem compose (e : Conv (wk (wk p) ⬝ y ⬝ x) goal) (f g z : T n) :
    Conv (call p (call p (k ⬝ f) g) k ⬝ k ⬝ z) (f ⬝ (g ⬝ z)) :=
  (act e _ _ _ _).trans ((act e _ _ _ _).trans (.ap (k_two _ _) (.refl _)))

theorem open_tests (h : Test c) : Exchange c ∧ Composition c := by
  obtain ⟨p,hp,e⟩ := h
  have hk : Tree (basis c) (k : T 2) := .atom (.tail _ (.head _))
  have hf : Tree (basis c) (var (n := 2) none) := .name _
  have hg : Tree (basis c) (var (n := 2) (some none)) := .name _
  have hi : Tree (basis c) (ident p) := .ap (call_tree hp hk hk) hk
  constructor
  · refine ⟨_,.ap (call_tree hp hi (.ap hk hf)) hk,?_⟩
    change Conv (wk (call p (ident p) (k ⬝ var (n := 2) none)) ⬝ k ⬝ _) _
    rw [lift]
    have q : wk (ident (n := 2) p) = ident p := by
      change wk (call p (n := 2) k k) ⬝ k = ident p
      rw [lift]
      rfl
    rw [q]
    exact exchange e _ _
  · refine ⟨_,.ap (call_tree hp (call_tree hp (.ap hk hf) hg) hk) hk,?_⟩
    change Conv (wk (call p (call p (k ⬝ var (n := 2) none) (var (n := 2) (some none))) k) ⬝ k ⬝ _) _
    rw [lift,lift]
    exact compose e Cancel.f Cancel.g Cancel.x

def linear : T 0 := lam (lam (lam (lam goal)))

theorem apply_linear {q : T 0} (e : Conv q linear) :
    Conv (sub Empty.elim q ⬝ a ⬝ b ⬝ y ⬝ x) goal := by
  have v := Cancel.conv_substitute e (n := 4) Empty.elim
  exact (Conv.ap (Conv.ap (Conv.ap (Conv.ap v (.refl _)) (.refl _)) (.refl _)) (.refl _)).trans
    ((Conv.ap (Conv.ap (Conv.ap (Conv.beta (lam (lam (lam goal))) a Empty.elim)
      (.refl b)) (.refl y)) (.refl x)).trans
    ((Conv.ap (Conv.ap (Conv.beta (lam (lam goal)) b (cons a Empty.elim)) (.refl y)) (.refl x)).trans
    ((Conv.ap (Conv.beta (lam goal) y (cons b (cons a Empty.elim))) (.refl x)).trans
      (Conv.beta goal x (cons y (cons b (cons a Empty.elim)))))))

theorem from_linear (h : Represents (basis c) linear) : Test c := by
  obtain ⟨q,t,e⟩ := h
  refine ⟨_,.ap (.ap (Consume.from_closed t) (Tree.name (d := 2) (some none)))
    (Tree.name (d := 2) none),?_⟩
  change Conv (wk (wk (sub Empty.elim q)) ⬝ a ⬝ b ⬝ y ⬝ x) _
  rw [RankOpen.closed,RankOpen.closed]
  exact apply_linear e

theorem exact_test (rep : SinglePayload.repeated c) :
    Complete (basis c) ↔ Test c :=
  ⟨fun h => from_linear (h linear),fun t => (SingleOpen.criterion rep).mpr (open_tests t)⟩

theorem exact_closed (rep : SinglePayload.repeated c) :
    Complete (basis c) ↔ Represents (basis c) linear :=
  ⟨fun h => h _,fun v => (exact_test rep).mpr (from_linear v)⟩

end FrontierResearch.SingleTest

import FrontierResearch.SingleOrigin

/-! Two open tests. The witnesses may repeat, omit or share their
older parameters. The last input must be a new name. -/
namespace FrontierResearch.SingleOpen
open T SingleWire SingleFresh SingleJoint
open Consume (Tree)
open Cancel (conv_substitute x f g target)
open TriadRows (Row)
open LastBlock (basis)

def Exchange (c : Row) :=
  ∃ p : T 2, Tree (basis c) p ∧ Conv (wk p ⬝ x) (x ⬝ f)

def Composition (c : Row) :=
  ∃ p : T 2, Tree (basis c) p ∧ Conv (wk p ⬝ x) target

theorem required (h : Complete (basis c)) : Exchange c ∧ Composition c := by
  constructor
  · let d := var (n := 2) none ⬝ var (some none)
    obtain ⟨p,a,b⟩ := h (lam (lam d))
    refine ⟨_,.ap (Consume.from_closed a) (Tree.name (d := 2) none),?_⟩
    change Conv (wk (sub Empty.elim p) ⬝ f ⬝ x) _
    rw [RankOpen.closed]
    have e := conv_substitute b (n := 3) Empty.elim
    exact (Conv.ap (Conv.ap e (.refl _)) (.refl _)).trans
      ((Conv.ap (Conv.beta (lam d) f Empty.elim) (.refl x)).trans (Conv.beta d x (cons f Empty.elim)))
  · obtain ⟨p,a,b⟩ := h Consume.composition
    refine ⟨_,.ap (.ap (Consume.from_closed a) (Tree.name (d := 2) none)) (Tree.name (d := 2) (some none)),?_⟩
    change Conv (wk (sub Empty.elim p) ⬝ f ⬝ g ⬝ x) _
    rw [RankOpen.closed]
    let d := var (n := 3) (some (some none)) ⬝ (var (some none) ⬝ var none)
    have e := conv_substitute b (n := 3) Empty.elim
    exact (Conv.ap (Conv.ap (Conv.ap e (.refl _)) (.refl _)) (.refl _)).trans
      ((Conv.ap (Conv.ap (Conv.beta (lam (lam d)) f Empty.elim) (.refl g)) (.refl x)).trans
        ((Conv.ap (Conv.beta (lam d) g (cons f Empty.elim)) (.refl x)).trans
          (Conv.beta d x (cons g (cons f Empty.elim)))))

variable {c : Row} {m n : Nat} {p : T m} {s : V m → Prop} {i j : V m}

theorem subst (t : Thin c s p) (σ : V m → T n) (h : ∀ i, Tree (basis c) (σ i)) :
    Tree (basis c) (sub σ p) := by
  induction t with
  | name i => exact h i
  | atom e =>
    erw [Parallel.sub_sub]
    have eq : (fun i : V 0 => sub σ (Empty.elim i)) = Empty.elim := by funext i; cases i
    rw [eq]
    exact .atom e
  | ap _ _ _ a b => exact .ap a b

theorem instantiate (p : T m) (σ : V m → T n) (a : T n) :
    sub (cons a σ) (wk p ⬝ var none) = sub σ p ⬝ a := by
  change sub (cons a σ) (ren some p) ⬝ a = _
  erw [Parallel.sub_ren]
  rfl

theorem turn (t : Exchange c) (n : Nat) :
    ∃ l : T (n+1) → T (n+1), Context c l ∧ ∀ a z, Conv (l a ⬝ z) (z ⬝ a) := by
  obtain ⟨q,b,e⟩ := t
  obtain ⟨m,p,v,r,h,w,rfl⟩ := fresh b
  obtain ⟨i,u⟩ := SingleOrigin.turn e
  letI := SingleSelect.decidableV m
  let σ (a : T (n+1)) (j : V m) := if j = i then a else k
  refine ⟨fun a => sub (σ a) p,SingleSelect.one h (w i) (σ := σ) ?_ ?_,?_⟩
  · intro a
    simp only [σ,↓reduceIte]
  · exact fun j _ ne => ⟨_,old_k _,fun a => if_neg ne⟩
  · intro a z
    have t := conv_substitute u (cons z (σ a))
    rw [instantiate] at t
    change Conv _ (z ⬝ σ a i) at t
    simpa only [σ,↓reduceIte] using t

def choose (i j : V m) (a b : T n) (v : V m) : T n :=
  letI := SingleSelect.decidableV m
  if v = i then a else if v = j then b else k

theorem choose_i (i j : V m) (a b : T n) : choose i j a b i = a := by
  simp only [choose,↓reduceIte]

theorem choose_j (e : i ≠ j) (a b : T n) : choose i j a b j = b := by
  simp only [choose,Ne.symm e,↓reduceIte]

theorem put (h : Thin c s p) (v : ∃ t, Conv p (lam t))
    (i j : V m) {a b : T (n+1)} (ha : Old c a) (hb : Old c b) :
    Exposes c (sub (choose i j a b) p) := by
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  obtain ⟨t,v⟩ := v
  let σ := choose i j a b
  have ts (l : V m) : Tree (basis c) (σ l) := by
    unfold σ choose
    split
    · exact ha
    split
    · exact hb
    exact .atom (.tail _ (.head _))
  refine ⟨_,subst h σ ts,?_,_,conv_substitute v σ⟩
  unfold wk
  erw [Parallel.ren_sub]
  congr 1
  funext l
  unfold σ choose
  split
  · rfl
  split <;> rfl

theorem compose (t : Composition c) (n : Nat) :
    ∃ h : T (n+1) → T (n+1) → T (n+1), Joint c h ∧
      (∀ {a b}, Old c a → Old c b → Exposes c (h a b)) ∧
      (∀ a b z, Conv (h a b ⬝ z) (a ⬝ (b ⬝ z))) := by
  obtain ⟨q,b,e⟩ := t
  obtain ⟨m,p,v,r,h,w,rfl⟩ := fresh b
  obtain ⟨i,j,ne,u⟩ := SingleOrigin.comp e
  refine ⟨fun a b => sub (choose i j a b) p,
    SingleSelect.two h (w i) (w j) ne (σ := choose i j)
      (choose_i i j) (choose_j ne) ?_,put h (SingleOrigin.opens u) i j,?_⟩
  · intro l _ a b x y
    simp only [choose,a,b,↓reduceIte]
  · intro a b z
    have t := conv_substitute u (cons z (choose i j a b))
    rw [instantiate] at t
    change Conv _ (choose i j a b i ⬝ (choose i j a b j ⬝ z)) at t
    rw [choose_i,choose_j ne] at t
    exact t

theorem build (e : Exchange c) (b : Composition c) (n : Nat) :
    Nonempty (SingleMarker.Kit c n) := by
  obtain ⟨l,t,u⟩ := turn e n
  obtain ⟨h,j,r,v⟩ := compose b n
  have hk : Old c (k : T (n+1)) := old_k c
  have ii (z : T (n+1)) : Conv (h (l k) k ⬝ z) z :=
    (v _ _ _).trans ((u _ _).trans (k_two _ _))
  let w : Tools c n :=
    ⟨h (l k) k,l,h,plug (f := fun x => h x k) (first j hk) (plug t hk),plug t,first j,r,ii,u,v⟩
  exact kit w t j

theorem criterion (rep : SinglePayload.repeated c) :
    Complete (basis c) ↔ Exchange c ∧ Composition c :=
  ⟨required,fun h => SingleRead.sufficient rep (build h.1 h.2)⟩

end FrontierResearch.SingleOpen

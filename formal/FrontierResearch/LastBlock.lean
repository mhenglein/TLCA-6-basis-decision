import FrontierResearch.RankPack

/-! When the last variable always enters through the same one-variable
tree, a nontrivial tree blocks composition. This is exact for an arbitrary
ternary template paired with K. The two older names need not be linear. -/
namespace FrontierResearch.LastBlock
open T Head Cancel Consume
open TriadRows (Row hole kr gr)

def basis (c : Row) : List Rule := [⟨3, c⟩, K]

/-- Interpret every leaf of the one-letter tree as the final parameter. -/
def last : Body 1 → Row
  | .leaf _ => hole
  | .fork p q => .fork (last p) (last q)

/-- Replace every occurrence of x by the same block. -/
def graft (r : Body 1) : Row → Row
  | .leaf none => last r
  | .leaf (some i) => .leaf (some i)
  | .fork p q => .fork (graft r p) (graft r q)

theorem unchanged (i : V 1) (c : Row) : graft (.leaf i) c = c := by
  induction c with
  | leaf j => cases j <;> rfl
  | fork p q hp hq => rw [graft, hp, hq]

theorem last_head (r : Body 1) : ∃ j, Spine (n := 3) none (last r).term j := by
  induction r with
  | leaf => exact ⟨0, .base⟩
  | fork p q hp _ =>
    obtain ⟨j, h⟩ := hp
    exact ⟨j+1, .push h⟩

theorem fixed (r : Body 1) (σ : V 2 → T 2) :
    sub (give σ) (last r).term = (last r).term := by
  induction r with
  | leaf => rfl
  | fork p q hp hq => rw [last, Body.term, sub, hp, hq]

theorem plug_block (c : Row) (r : Body 1) (σ : V 2 → T 2) :
    sub (give σ) (graft r c).term = fill (sub (give σ) c.term) (last r).term := by
  induction c with
  | leaf j =>
    cases j with
    | none => exact fixed r σ
    | some i => exact (keep_fixed (σ i) _).symm
  | fork p q hp hq => rw [graft, Body.term, sub, Body.term, sub, fill_ap, hp, hq]

/-- If C[R[x]] gives f (g x), then R is injective on the argument x.
But a block headed by applied x cannot distinguish x from the lambda
that ignores the entire spine and returns R[x]. -/
theorem collision {u c : T 3} (h : Spine (n := 3) none u (j+1))
    (eq : Conv (fill c u) target) : False := by
  let v := pad (j+1) u
  have hv : Conv (fill (fill c u) v) (f ⬝ (g ⬝ v)) :=
    conv_substitute eq (cons v keep)
  rw [← fill_fill] at hv
  have impossible := expose_name (conv_head_cancel (conv_head_cancel
    (hv.symm.trans ((fill_conv c (eat_pad h u)).trans eq))))
  change Path (pad (j+1) u) x at impossible
  rw [pad_succ] at impossible
  cases impossible with
  | more step _ => cases step

theorem blocked (p q : Body 1) (c : Row) :
    ¬ Complete (basis (graft (.fork p q) c)) := by
  intro complete
  obtain ⟨σ, _, eq⟩ := distinguished (b := graft (.fork p q) c) complete (by
    intro m d mem
    rcases List.mem_cons.mp mem with e | r
    · exact .inr (.inr e)
    have hk := List.mem_singleton.mp r
    unfold K at hk
    cases hk
    exact .inl True.intro)
  rw [plug_block] at eq
  obtain ⟨j, hp⟩ := last_head p
  exact collision (j := j) (.push hp) eq

theorem exact_graft (r : Body 1) (c : Row) :
    Complete (basis (graft r c)) ↔ (∃ i, r = .leaf i) ∧ Complete (basis c) := by
  cases r with
  | leaf i =>
    rw [unchanged]
    exact ⟨fun h => ⟨⟨i, rfl⟩, h⟩, fun h => h.2⟩
  | fork p q =>
    constructor
    · exact fun h => (blocked p q c h).elim
    · rintro ⟨⟨i, e⟩, _⟩
      cases e

/-- Optional lists of arguments built from x. Each older parameter occurs
once. The two live x leaves are the last operands on their spines. -/
def feed (a : Row) : List (Body 1) → Row
  | [] => a
  | p :: ps => feed (.fork a (last p)) ps

def shape (swap : Bool) (ps qs : List (Body 1)) : Row :=
  let a := if swap then gr else kr
  let b := if swap then kr else gr
  .fork (.fork (feed a ps) hole) (.fork (feed b qs) hole)

def delay (t : T n) : Nat → T n
  | 0 => t
  | j+1 => k ⬝ delay t j

theorem delay_tree {B : List Rule} (hk : K ∈ B) {t : T n} (ht : Tree B t) (j : Nat) :
    Tree B (delay t j) := by
  induction j with
  | zero => exact ht
  | succ _ ih => exact .ap (.atom hk) ih

theorem drop (ps : List (Body 1)) (σ : V 3 → T (n+1)) (t : T n) {a : Row}
    (h : Conv (sub σ a.term) (wk (delay t ps.length))) :
    Conv (sub σ (feed a ps).term) (wk t) := by
  induction ps generalizing a with
  | nil => exact h
  | cons p ps ih =>
    refine ih (a := .fork a (last p)) ?_
    exact (Conv.ap h (.refl (sub σ (last p).term))).trans
      (k_two (wk (delay t ps.length)) _)

/-- Supply the older terms in the required order. No closed permutation
or ability to abstract over the input is assumed. -/
theorem shape_complete (swap : Bool) (ps qs : List (Body 1)) :
    Complete (basis (shape swap ps qs)) := by
  let c := shape swap ps qs
  let B := basis c
  have hk : K ∈ B := .tail _ (.head _)
  apply RankOpen.enough hk
  intro n a b ta tb
  let A := delay a ps.length
  let D := delay b qs.length
  have tA := delay_tree hk ta ps.length
  have tD := delay_tree hk tb qs.length
  let rule := sub (n := n) Empty.elim (Rule.term ⟨3,c⟩)
  have tr : Tree B rule := .atom (.head _)
  cases swap with
  | false =>
    let σ : V 3 → T (n+1) := liftSub (cons D (cons A Empty.elim))
    have l := drop ps σ a (a := kr) (.refl _)
    have r := drop qs σ b (a := gr) (.refl _)
    exact ⟨_, .ap (.ap tr tA) tD, (RankPack.two c.term A D).trans
      (.lam (.ap (.ap l (.refl (@var (n+1) none))) (.ap r (.refl (@var (n+1) none)))))⟩
  | true =>
    let σ : V 3 → T (n+1) := liftSub (cons A (cons D Empty.elim))
    have l := drop ps σ a (a := gr) (.refl _)
    have r := drop qs σ b (a := kr) (.refl _)
    exact ⟨_, .ap (.ap tr tD) tA, (RankPack.two c.term D A).trans
      (.lam (.ap (.ap l (.refl (@var (n+1) none))) (.ap r (.refl (@var (n+1) none)))))⟩

/-- A decision criterion on the whole family, with arbitrary padding,
block size and either order of the two single-use arguments. -/
theorem classification (swap : Bool) (ps qs : List (Body 1)) (r : Body 1) :
    Complete (basis (graft r (shape swap ps qs))) ↔ ∃ i, r = .leaf i :=
  (exact_graft r _).trans ⟨And.left, fun h => ⟨h, shape_complete swap ps qs⟩⟩

theorem swapped : Complete (basis (.fork (.fork gr hole) (.fork kr hole))) :=
  shape_complete true [] []

theorem doubled : ¬ Complete (basis (.fork (.fork kr (.fork hole hole))
    (.fork gr (.fork hole hole)))) :=
  blocked (.leaf none) (.leaf none) S.body

end FrontierResearch.LastBlock

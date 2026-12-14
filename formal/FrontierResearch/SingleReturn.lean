import FrontierResearch.SingleWordTest

/-! A term always returns to z if from any prescribed stack some further operands expose z. The prescribed stack can itself contain z, or arbitrary active terms. -/
namespace FrontierResearch.SingleReturn
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleYield (lift)

def To (c : Row) (p z : Raw) :=
  ∀ l : List Raw, ∃ t r, Path c (stack p (l ++ t)) (stack z r)

def Returns (c : Row) (p : Raw) := ∀ z, To c (p ⋄ z) z

def Kind (c : Row) (p : Raw) := Returns c p ∨ Path c p .u

theorem refl (c : Row) (p : Raw) : To c p p := by
  intro l
  exact ⟨[],_,.done⟩

theorem before (h : Path c p q) (g : To c q z) : To c p z := by
  intro l
  obtain ⟨t,r,e⟩ := g l
  exact ⟨t,r,SingleArity.trans (lift h _) e⟩

theorem after (h : To c p q) (g : To c q z) : To c p z := by
  intro l
  obtain ⟨t,r,e⟩ := h l
  obtain ⟨v,s,d⟩ := g r
  refine ⟨t ++ v,s,?_⟩
  rw [← List.append_assoc,stack_append]
  rw [stack_append] at d
  exact SingleArity.trans (lift e _) d

theorem given (h : To c p z) (l : List Raw) : To c (stack p l) z := by
  intro t
  obtain ⟨q,r,e⟩ := h (l ++ t)
  rw [List.append_assoc,stack_append] at e
  exact ⟨q,r,e⟩

theorem arg (h : To c p z) (x : Raw) : To c (p ⋄ x) z := given h [x]

theorem next (h : ∀ x, To c (p ⋄ x) z) : To c p z := by
  intro l
  cases l with
  | nil =>
    obtain ⟨t,r,e⟩ := h .k []
    exact ⟨.k :: t,r,e⟩
  | cons x l => exact h x l

theorem back (s : Step c p q) (v : Kind c q) : Kind c p := by
  rcases v with e | e
  · exact .inl (fun z => before (.more (.left s) .done) (e z))
  · exact .inr (.more s e)

theorem returnsK (c : Row) : Returns c .k :=
  fun _ => next (fun _ => before (.more .k .done) (refl _ _))

theorem fromTwo (v : ∀ y w, SingleYield.Arrive c (p ⋄ y ⋄ w) z d) : To c p z := by
  refine next (fun y => next (fun w => ?_))
  obtain ⟨_,_,h⟩ := v y w
  exact before h (given (refl _ _) _)

open T
open LastBlock (basis)

def turn : T 0 := lam (lam (var none ⬝ var (some none)))

theorem target (h : Represents (basis c) turn) :
    ∃ p, old p ∧ Path c (p ⋄ X ⋄ .k ⋄ F) X ∧ ∃ q, Path c (p ⋄ X ⋄ F) (F ⋄ q) := by
  let t := var (n := 2) none ⬝ var (some none)
  obtain ⟨u,b,e⟩ := h
  obtain ⟨p,hp,r⟩ := SingleStore.pure_tree b
  have d := Cancel.conv_substitute e (n := 2) Empty.elim
  rw [← r] at d
  let x := interp c X
  have act (y : Raw) : Conv (interp c (p ⋄ X ⋄ y)) (interp c y ⬝ x) :=
    (Conv.ap (Conv.ap d (.refl x)) (.refl (interp c y))).trans
      ((Conv.ap (Conv.beta (lam t) x Empty.elim) (.refl _)).trans
        (Conv.beta t (interp c y) (cons x Empty.elim)))
  obtain ⟨q,v,_⟩ := unary (p := p ⋄ X ⋄ F) (i := some none) (act F)
  exact ⟨p,SingleVisible.plain hp,
    bare ((Conv.ap (act .k) (.refl (interp c F))).trans (k_two _ _)),q,v⟩

theorem cannot (v : Returns c p) (e : Path c (p ⋄ X ⋄ F) (F ⋄ q)) : False := by
  obtain ⟨t,r,d⟩ := v X [F]
  have keep (l : List Raw) (v : Raw) (a : SingleHead.atF v) : SingleHead.atF (stack v l) := by
    induction l generalizing v with
    | nil => exact a
    | cons x _ ih => exact ih (v ⋄ x) a
  exact SingleHead.no_hit (p := stack X r) (remains _ rfl)
    (preserve (P := SingleHead.Hit c) (fun m => (SingleHead.hit_step m).mp) d
      ⟨_,lift e t,keep t (F ⋄ q) rfl⟩)

theorem noU (v : Path c p .u) (e : Path c (p ⋄ X ⋄ F) (F ⋄ q)) : False := by
  have h := preserve (P := SingleHead.Hit c) (fun m => (SingleHead.hit_step m).mp)
    (lift v [X,F]) ⟨_,e,rfl⟩
  obtain ⟨y,r,a⟩ := h
  change Path c (.u ⋄ X ⋄ F) y at r
  cases r with
  | done => contradiction
  | more m _ =>
    cases m with
    | left g => cases g with | left j => cases j

end FrontierResearch.SingleReturn

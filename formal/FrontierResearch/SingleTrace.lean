import FrontierResearch.LastBlock
import FrontierResearch.BinaryBridge

/-! Consequences of *closed* β completeness. Whole head steps on tagged
K,U trees suffice to observe a free name and its exact number of arguments.
No move inside a stored operand is needed until its parent is exposed. -/
namespace FrontierResearch.SingleTrace
open T Head
open TriadRows (Row)
open LastBlock (basis)

inductive Raw
  | name (i : V 2)
  | k
  | u
  | ap (p q : Raw)

infixl:70 " ⋄ " => Raw.ap
abbrev X := Raw.name (none : V 2)
abbrev F := Raw.name (some none : V 2)

def old : Raw → Prop
  | .name i => i ≠ none
  | .k | .u => True
  | p ⋄ q => old p ∧ old q

def assign (a b z : Raw) : V 3 → Raw
  | none => z
  | some none => b
  | some (some none) => a

def run (a b z : Raw) : Row → Raw
  | .leaf i => assign a b z i
  | .fork p q => run a b z p ⋄ run a b z q

def interp (c : Row) : Raw → T 2
  | .name i => var i
  | .k => k
  | .u => sub Empty.elim (Rule.term ⟨3,c⟩)
  | p ⋄ q => interp c p ⬝ interp c q

inductive Step (c : Row) : Raw → Raw → Prop
  | k {p q} : Step c (.k ⋄ p ⋄ q) p
  | u {a b z} : Step c (.u ⋄ a ⋄ b ⋄ z) (run a b z c)
  | left {p q r} : Step c p q → Step c (p ⋄ r) (q ⋄ r)

inductive Path (c : Row) : Raw → Raw → Prop
  | done {p} : Path c p p
  | more {p q r} : Step c p q → Path c q r → Path c p r

theorem preserve {P : Raw → Prop} (h : ∀ {p q}, Step c p q → P p → P q)
    (s : Path c p q) : P p → P q := by
  induction s with
  | done => exact id
  | more m _ ih => exact fun a => ih (h m a)

theorem run_old (c : Row) (ha : old a) (hb : old b) (hz : old z) :
    old (run a b z c) := by
  induction c with
  | leaf i => match i with
    | none => exact hz
    | some none => exact hb
    | some (some none) => exact ha
  | fork _ _ f g => exact ⟨f,g⟩

theorem step_old (s : Step c p q) (h : old p) : old q := by
  induction s with
  | k => exact h.1.2
  | u => exact run_old c h.1.1.2 h.1.2 h.2
  | left _ ih => exact ⟨ih h.1,h.2⟩

theorem interp_run (c d : Row) (a b z : Raw) :
    interp c (run a b z d) =
      sub (cons (interp c z) (cons (interp c b) (cons (interp c a) Empty.elim))) d.term := by
  induction d with
  | leaf i => match i with
    | none | some none | some (some none) => rfl
  | fork _ _ f g => rw [run,interp,Body.term,sub,f,g]

theorem simulate (s : Step c p q) : ∃ l, Timed (interp c p) (interp c q) (l+1) := by
  induction s with
  | @k a b =>
    exact ⟨1,.next (.left (BinaryBridge.take (m := 0) (lam (var (some none))) Empty.elim (interp c a)))
      (.next (BinaryBridge.take (m := 1) (var (some none)) (cons (interp c a) Empty.elim)
        (interp c b)) (.done _))⟩
  | @u a b z =>
    rw [interp_run]
    open BinaryBridge in
      exact ⟨2,.next (.left (.left (take (lam (lam c.term)) Empty.elim (interp c a))))
        (.next (.left (take (lam c.term) (cons (interp c a) Empty.elim) (interp c b)))
          (.next (take c.term (cons (interp c b) (cons (interp c a) Empty.elim)) (interp c z))
            (.done _)))⟩
  | left _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,BinaryBridge.replay h _⟩

inductive Neutral (i : V 2) : Raw → Nat → Prop
  | base : Neutral i (.name i) 0
  | arg {p a l} : Neutral i p l → Neutral i (p ⋄ a) (l+1)

theorem neutral_interp (h : Neutral i p n) (c : Row) : Spine i (interp c p) n := by
  induction h with
  | base => exact .base
  | arg _ ih => exact .push ih

inductive Partial : Raw → Prop
  | k : Partial .k
  | u : Partial .u
  | k1 {a} : Partial (.k ⋄ a)
  | u1 {a} : Partial (.u ⋄ a)
  | u2 {a b} : Partial (.u ⋄ a ⋄ b)

theorem classify (c : Row) (p : Raw) :
    (∃ i n, Neutral i p n) ∨ (∃ q, Step c p q) ∨ Partial p := by
  induction p with
  | name i => exact .inl ⟨_,_,.base⟩
  | k => exact .inr (.inr .k)
  | u => exact .inr (.inr .u)
  | ap _ _ ih _ =>
    rcases ih with ⟨_,_,h⟩ | ⟨_,h⟩ | h
    · exact .inl ⟨_,_,.arg h⟩
    · exact .inr (.inl ⟨_,.left h⟩)
    · cases h with
      | k => exact .inr (.inr .k1)
      | u => exact .inr (.inr .u1)
      | k1 => exact .inr (.inl ⟨_,.k⟩)
      | u1 => exact .inr (.inr .u2)
      | u2 => exact .inr (.inl ⟨_,.u⟩)

theorem partial_lam (h : Partial p) (c : Row) : ∃ b, Conv (interp c p) (lam b) := by
  cases h with
  | k | u => exact ⟨_,.refl _⟩
  | k1 => exact ⟨_,k_one _⟩
  | u1 => exact ⟨_,Conv.beta (lam (lam c.term)) _ Empty.elim⟩
  | u2 => exact ⟨_,RankPack.two c.term _ _⟩

theorem follow {s t v : T n} (p : Timed s t d) (q : Timed s v m)
    (h : Spine i v count) : ∃ l, Timed t v l ∧ l+d = m := by
  induction p generalizing m with
  | done => exact ⟨_,q,rfl⟩
  | next step _ ih =>
    cases q with
    | done => exact (h.stuck step).elim
    | next step' tail =>
      cases step.unique step'
      obtain ⟨_,r,e⟩ := ih tail
      exact ⟨_,r,congrArg Nat.succ e⟩

theorem grouped (t : Timed (interp c p) v l) (h : Spine i v n) :
    ∃ q, Path c p q ∧ Neutral i q n ∧ Conv (interp c p) (interp c q) := by
  induction l using Nat.strongRecOn generalizing p with
  | ind l ih =>
    rcases classify c p with ⟨_,_,a⟩ | ⟨q,s⟩ | partialHead
    · obtain ⟨rfl,rfl⟩ := Cancel.same_spine (neutral_interp a c) t.path h
      exact ⟨_,.done,a,.refl _⟩
    · obtain ⟨j,u⟩ := simulate s
      obtain ⟨d,r,e⟩ := follow u t h
      have lt : d < l := e ▸ Nat.lt_add_of_pos_right (Nat.succ_pos _)
      obtain ⟨_,path,head,eq⟩ := ih d lt r
      exact ⟨_,.more s path,head,(Cancel.steps_conv u.path.steps).trans eq⟩
    · obtain ⟨_,eq⟩ := partial_lam partialHead c
      obtain ⟨_,a,b⟩ := expose (eq.symm.trans (Cancel.steps_conv t.path.steps)) h
      cases a with
      | refl => cases b
      | more m _ => cases m

theorem bare (eq : Conv (interp c p) (var i)) : Path c p (.name i) := by
  obtain ⟨_,t⟩ := Timed.measure (expose_name eq)
  obtain ⟨q,path,h,_⟩ := grouped t .base
  cases h
  exact path

theorem unary (eq : Conv (interp c p) (var i ⬝ a)) :
    ∃ q, Path c p (.name i ⋄ q) ∧ Conv (interp c q) a := by
  obtain ⟨_,r,h⟩ := expose eq (.push .base)
  obtain ⟨_,t⟩ := Timed.measure r
  obtain ⟨_,path,b,e⟩ := grouped t h
  cases b with
  | arg z =>
    cases z
    exact ⟨_,path,Cancel.conv_head_cancel (e.symm.trans eq)⟩

theorem from_built (h : Built (basis c) t) :
    ∃ p, old p ∧ interp c p = sub Empty.elim t := by
  induction h with
  | atom mem =>
    rcases List.mem_cons.mp mem with rfl | hk
    · exact ⟨.u,True.intro,rfl⟩
    cases List.mem_singleton.mp hk
    exact ⟨.k,True.intro,rfl⟩
  | ap _ _ ih ik =>
    obtain ⟨p,hp,e⟩ := ih
    obtain ⟨q,hq,d⟩ := ik
    exact ⟨p ⋄ q,⟨hp,hq⟩,by rw [interp,e,d]; rfl⟩

/-- Represent the closed λf x.t and supply both fresh names. -/
theorem probe (complete : Complete (basis c)) (t : T 2) :
    ∃ p, old p ∧ Conv (interp c (p ⋄ X)) t := by
  obtain ⟨u,h,e⟩ := complete (lam (lam t))
  obtain ⟨p,hp,r⟩ := from_built h
  have d := Cancel.conv_substitute e (n := 2) Empty.elim
  rw [← r] at d
  let f := interp c F
  let x := interp c X
  have a := (Conv.ap (Conv.ap d (.refl f)) (.refl x)).trans
    ((Conv.ap (Conv.beta (lam t) f Empty.elim) (.refl x)).trans
      (Conv.beta t x (cons f Empty.elim)))
  have idSub : cons x (cons f Empty.elim) = (fun i => var (id i) : V 2 → T 2) := by
    funext i
    match i with
    | none | some none => rfl
  rw [idSub,sub_renaming,ren_id] at a
  exact ⟨p ⋄ F,⟨hp,by exact fun h => nomatch h⟩,a⟩

theorem identity (h : Complete (basis c)) : ∃ p, old p ∧ Path c (p ⋄ X) X := by
  obtain ⟨p,a,b⟩ := probe h (var none)
  exact ⟨p,a,bare b⟩

theorem exchange (h : Complete (basis c)) :
    ∃ p q, old p ∧ Path c (p ⋄ X) (X ⋄ q) ∧ Path c q F := by
  obtain ⟨p,a,b⟩ := probe h (var none ⬝ var (some none))
  obtain ⟨q,r,d⟩ := unary b
  exact ⟨p,q,a,r,bare d⟩

/-- The repeated free name suffices for all the composition obstructions. -/
theorem twice (h : Complete (basis c)) :
    ∃ p q r, old p ∧ Path c (p ⋄ X) (F ⋄ q) ∧ Path c q (F ⋄ r) ∧ Path c r X := by
  obtain ⟨p,a,b⟩ := probe h (var (some none) ⬝ (var (some none) ⬝ var none))
  obtain ⟨q,r,d⟩ := unary b
  obtain ⟨v,s,e⟩ := unary d
  exact ⟨p,q,v,a,r,s,bare e⟩

end FrontierResearch.SingleTrace

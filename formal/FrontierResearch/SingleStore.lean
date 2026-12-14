import FrontierResearch.SinglePower

/-! Exchange from a closed witness. A stored application P f with P
closed is harmless if it cannot expose f after any number of X fillers
and if the rule preserves the invariant below. -/
namespace FrontierResearch.SingleStore
open SingleTrace SingleHead SingleShape
open TriadRows (Row hole)
open LastBlock (basis)
open T

def closed : Raw → Prop
  | .k | .u => True
  | .name _ => False
  | p ⋄ q => closed p ∧ closed q

theorem run_closed (c : Row) (ha : closed a) (hb : closed b) (hz : closed z) :
    closed (run a b z c) := by
  induction c with
  | leaf i => match i with
    | none => exact hz
    | some none => exact hb
    | some (some none) => exact ha
  | fork _ _ f g => exact ⟨f,g⟩

theorem step_closed (s : Step c p q) (h : closed p) : closed q := by
  induction s with
  | k => exact h.1.2
  | u => exact run_closed c h.1.1.2 h.1.2 h.2
  | left _ ih => exact ⟨ih h.1,h.2⟩

theorem pure_tree (h : Built (basis c) t) :
    ∃ p, closed p ∧ interp c p = sub Empty.elim t := by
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

theorem required (h : Complete (basis c)) :
    ∃ p q, closed p ∧ Path c (p ⋄ F ⋄ X) (X ⋄ q) ∧ Path c q F := by
  let t := var (n := 2) none ⬝ var (some none)
  obtain ⟨u,b,e⟩ := h (lam (lam t))
  obtain ⟨p,hp,r⟩ := pure_tree b
  have d := Cancel.conv_substitute e (n := 2) Empty.elim
  rw [← r] at d
  let f := interp c F
  let x := interp c X
  have a : Conv (interp c (p ⋄ F ⋄ X)) (x ⬝ f) :=
    (Conv.ap (Conv.ap d (.refl f)) (.refl x)).trans
      ((Conv.ap (Conv.beta (lam t) f Empty.elim) (.refl x)).trans
        (Conv.beta t x (cons f Empty.elim)))
  obtain ⟨q,m,s⟩ := unary a
  exact ⟨p,q,hp,m,bare s⟩

/-- In a lock the prefix may mention neither name. Merely requiring
absence of f would permit the forbidden terminal expression x f. -/
inductive Safe (c : Row) : Raw → Prop
  | x : Safe c X
  | k : Safe c .k
  | u : Safe c .u
  | over {q} : Safe c (F ⋄ q)
  | lock {p} : closed p → ¬ Later c (p ⋄ F) → Safe c (p ⋄ F)
  | ap {p q} : Safe c p → Safe c q → Safe c (p ⋄ q)

theorem safe_closed (h : closed p) : Safe c p := by
  induction p with
  | name => contradiction
  | k => exact .k
  | u => exact .u
  | ap _ _ f g => exact .ap (f h.1) (g h.2)

def RuleOK (c : Row) := ∀ {a b z}, Safe c (.u ⋄ a ⋄ b ⋄ z) → Safe c (run a b z c)

theorem maintain (ok : RuleOK c) (m : Step c p q) (h : Safe c p) : Safe c q := by
  induction m with
  | left m ih =>
    cases h with
    | over => cases m
    | lock hp n => exact .lock (step_closed m hp) (fun h => n ((later_step (.left m)).mpr h))
    | ap a b => exact .ap (ih a) b
  | k =>
    cases h with
    | lock a _ => exact safe_closed a.2
    | ap f _ =>
      cases f with
      | lock _ e => exact (e (earlier ((later_step .k).mpr ⟨0,_,.done,rfl⟩))).elim
      | ap _ a => exact a
  | u => exact ok h

theorem fails (ok : RuleOK c) : ¬ Complete (basis c) := by
  intro complete
  obtain ⟨p,q,h,s,t⟩ := required complete
  have n : ¬ Later c (p ⋄ F) := fun a =>
    no_later (p := X ⋄ q) rfl (preserve (fun m => (later_step m).mp) s (later_ap a X))
  have v := preserve (maintain ok) s (.ap (.lock h n) .x)
  cases v with
  | lock a _ => exact a
  | ap _ b => cases preserve (maintain ok) t b

end FrontierResearch.SingleStore

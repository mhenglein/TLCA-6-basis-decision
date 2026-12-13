import FrontierResearch.BinaryBound
import FrontierResearch.Timed

/-! From a path to a bare variable in the lambda calculus to an
exposure by a tagged tree. We keep the raw witnesses distinct even
when their interpretations coincide. -/
namespace FrontierResearch.BinaryBridge
open BinaryBound T Head Parallel

abbrev Tree := Raw (V 2)

def tagTerm : Tag → T 2
  | .unary b => sub Empty.elim (close 1 b.term)
  | .binary b => sub Empty.elim (close 2 b.term)

def interp : Tree → T 2
  | .name x => var x
  | .rule r => tagTerm r
  | .ap f a => interp f ⬝ interp a

theorem interp_fill (σ : V n → Tree) (b : Body n) :
    interp (fill σ b) = sub (fun i => interp (σ i)) b.term := by
  induction b with
  | leaf => rfl
  | fork a b ha hb => rw [fill,interp,Body.term,sub,ha,hb]

theorem take (b : T (m+1)) (σ : V m → T n) (a : T n) :
    Move (sub σ (lam b) ⬝ a) (sub (cons a σ) b) := by
  rw [← plug_sub]
  exact .beta _ _

theorem unary (b : Body 1) (a : Tree) :
    Move (interp (.ap (.rule (.unary b)) a)) (interp (fill (oneSub a) b)) := by
  have eq : (fun i => interp (oneSub a i)) = cons (interp a) Empty.elim := by
    funext i
    match i with
    | none => rfl
  rw [interp_fill,eq]
  exact take b.term Empty.elim _

theorem binary (b : Body 2) (a c : Tree) :
    Timed (interp (.ap (.ap (.rule (.binary b)) a) c))
      (interp (fill (twoSub a c) b)) 2 := by
  have eq : (fun i => interp (twoSub a c i)) = cons (interp c) (cons (interp a) Empty.elim) := by
    funext i
    match i with
    | none | some none => rfl
  rw [interp_fill,eq]
  exact .next (.left (take (lam b.term) Empty.elim (interp a)))
    (.next (take b.term (cons (interp a) Empty.elim) (interp c)) (.done _))

theorem replay {t v : T n} (p : Timed t v l) (a : T n) : Timed (t ⬝ a) (v ⬝ a) l := by
  induction p with
  | done => exact .done _
  | next m _ ih => exact .next (.left m) ih

theorem sim {t v : Tree} (p : HeadStep t v) :
    ∃ i, Timed (interp t) (interp v) (i+1) := by
  induction p with
  | unary => exact ⟨0,.next (unary _ _) (.done _)⟩
  | binary => exact ⟨1,binary _ _ _⟩
  | left _ ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨i,replay h _⟩

theorem classify (t : Tree) : (∃ x, NameHead x t) ∨ (∃ u, HeadStep t u) ∨
    (∃ r, t = .rule r) ∨ (∃ b a, t = .ap (.rule (.binary b)) a) := by
  induction t with
  | name x => exact .inl ⟨x,.base⟩
  | rule r => exact .inr (.inr (.inl ⟨r,rfl⟩))
  | ap f a ih _ =>
    rcases ih with ⟨x,h⟩ | ⟨_,h⟩ | ⟨r,rfl⟩ | ⟨b,u,rfl⟩
    · exact .inl ⟨x,.app h⟩
    · exact .inr (.inl ⟨_,.left h⟩)
    · cases r with
      | unary b => exact .inr (.inl ⟨_,.unary⟩)
      | binary b => exact .inr (.inr (.inr ⟨b,a,rfl⟩))
    · exact .inr (.inl ⟨_,.binary⟩)

theorem suffix {s t : T n} {i : V n} (a : Timed s t l) (b : Timed s (var i) m) :
    ∃ k, Timed t (var i) k ∧ k+l = m := by
  induction a generalizing m with
  | done => exact ⟨_,b,rfl⟩
  | next p _ ih =>
    cases b with
    | done => cases p
    | next q h =>
      cases p.unique q
      obtain ⟨k,r,e⟩ := ih h
      exact ⟨k,r,congrArg Nat.succ e⟩

theorem varHead {x : V 2} {t : Tree} (h : NameHead x t) : ∃ m, Spine x (interp t) m := by
  induction h with
  | base => exact ⟨_,.base⟩
  | app _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.push q⟩

theorem stuck {b : T (n+1)} {i : V n} (h : Timed (lam b) (var i) l) : False := by
  cases h with
  | next m _ => cases m

theorem exposes {t : Tree} {i : V 2} (p : Timed (interp t) (var i) l) :
    ∃ m, Exposes i t m := by
  induction l using Nat.strongRecOn generalizing t with
  | ind l ih =>
    rcases classify t with ⟨x,h⟩ | ⟨u,m⟩ | ⟨r,rfl⟩ | ⟨b,a,rfl⟩
    · obtain ⟨_,q⟩ := varHead h
      have eq := (Cancel.same_spine q p.path .base).1
      exact ⟨0,.name (eq ▸ h)⟩
    · obtain ⟨j,step⟩ := sim m
      obtain ⟨k,path,e⟩ := suffix step p
      have lt : k < l := e ▸ Nat.lt_add_of_pos_right (Nat.succ_pos _)
      obtain ⟨_,h⟩ := ih k lt path
      exact ⟨_,.step m h⟩
    · cases r <;> exact (stuck p).elim
    · have q := take (lam b.term) Empty.elim (interp a)
      obtain ⟨_,rest,_⟩ := suffix (.next q (.done _)) p
      exact (stuck rest).elim


theorem no_body (b : Body 0) : False := by
  induction b with
  | leaf i => exact Empty.elim i
  | fork _ _ ih _ => exact ih

theorem raw_rule (r : Rule) (h : r.arity ≤ 2) :
    ∃ t : Tree, interp t = sub Empty.elim r.term := by
  cases r with
  | mk n b =>
    change n ≤ 2 at h
    match n with
    | 0 => exact (no_body b).elim
    | 1 => exact ⟨.rule (.unary b),rfl⟩
    | 2 => exact ⟨.rule (.binary b),rfl⟩
    | n+3 => exact (Nat.not_succ_le_self 2 (Nat.le_trans
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) h)).elim

theorem raw_tree {B : List Rule} (bound : ∀ r ∈ B, r.arity ≤ 2)
    {a : T 0} (h : Built B a) : ∃ t : Tree, interp t = sub Empty.elim a := by
  induction h with
  | atom mem => exact raw_rule _ (bound _ mem)
  | ap _ _ ih ik =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ik
    exact ⟨.ap p q,by rw [interp,hp,hq]; rfl⟩

def target : T 0 := lam (lam (lam (var none ⬝ var (some (some none)) ⬝ var (some none))))
abbrev A : V 2 := some none
abbrev B' : V 2 := none

theorem apply_target (u v w : T 2) :
    Conv (sub Empty.elim target ⬝ u ⬝ v ⬝ w) (w ⬝ u ⬝ v) := by
  let t : T 3 := var none ⬝ var (some (some none)) ⬝ var (some none)
  have p := Conv.beta (lam (lam t)) u Empty.elim
  have q := Conv.beta (lam t) v (cons u Empty.elim)
  exact (Conv.ap ((Conv.ap p (.refl v)).trans q) (.refl w)).trans
    (Conv.beta t w (cons v (cons u Empty.elim)))

theorem projection {p : Tree} {i : V 2} {r : Tag}
    (h : Conv (interp p ⬝ tagTerm r) (var i)) : ∃ k, Exposes i p k := by
  obtain ⟨_,q⟩ := Timed.measure (expose_name h)
  obtain ⟨m,s⟩ := exposes (t := .ap p (.rule r)) q
  rcases application_split i (p := p) (q := .rule r) (bound := m)
    ⟨m,Nat.le_refl _,s⟩ with ⟨_,_,g⟩ | ⟨_,_,g⟩
  · exact ⟨_,g⟩
  · exact (no_exposes_rule _ _ _ g).elim

/-- The same raw prefix must expose both fresh names. The test
projections need not belong to the input. -/
theorem impossible {B : List Rule} (bound : ∀ r ∈ B, r.arity ≤ 2) :
    ¬ Represents B target := by
  rintro ⟨a,built,eq⟩
  obtain ⟨p,h⟩ := raw_tree bound built
  let z := Raw.ap (Raw.ap p (Raw.name A)) (Raw.name B')
  have run (r : Tag) :
      Conv (interp z ⬝ tagTerm r) (tagTerm r ⬝ var A ⬝ var B') := by
    have u := Cancel.conv_substitute eq (n := 2) Empty.elim
    rw [← h] at u
    exact (Conv.ap (.ap (.ap u (.refl _)) (.refl _)) (.refl _)).trans (apply_target _ _ _)
  have first : Conv (tagTerm firstTag ⬝ var A ⬝ var B') (var A) := k_two _ _
  have second : Conv (tagTerm secondTag ⬝ var A ⬝ var B') (var B') :=
    Cancel.steps_conv (binary (.leaf none) (.name A) (.name B')).path.steps
  obtain ⟨_,f⟩ := projection ((run firstTag).trans first)
  obtain ⟨_,g⟩ := projection ((run secondTag).trans second)
  cases f.unique g

theorem incomplete (B : List Rule) (bound : ∀ r ∈ B, r.arity ≤ 2) : ¬ Complete B :=
  fun h => impossible bound (h target)

theorem control : ¬ Complete [K,Controls.I] := by
  apply incomplete
  intro r mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact Nat.le_refl 2
  cases List.mem_singleton.mp h
  exact (by decide : 1 ≤ 2)

end FrontierResearch.BinaryBridge

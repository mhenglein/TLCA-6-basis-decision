import FrontierResearch.SingleRightFilter

/-! Necessary conditions on the unconsumed target of an origin pass.
No normal form or liveness assumption is needed for the transfer lemmas. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (Row)

variable {c d : Row} {p p' q t t' a b z v : Raw}
  {e r s e' : List Raw} {i j n N : Nat}

/-- Follow one chosen occurrence down to a whole subterm, with its exact
entry stack. N bounds each individual pass used on a right edge. -/
inductive Entry (c : Row) (N : Nat) (t : Raw) (r : List Raw) : Raw → List Raw → Prop
  | hit : Entry c N t r t r
  | left {p a : Raw} {e : List Raw} : Entry c N t r p (a::e) → Entry c N t r (p ⋄ a) e
  | right {p a : Raw} {e s : List Raw} {n : Nat} :
      n ≤ N → Pass c p a e s n → Entry c N t r a s → Entry c N t r (p ⋄ a) e

theorem enter (bnd : n ≤ N) (h : Walk c a b z d v₀ e s n) (g : Entry c N t r (assign a b z v₀) s) :
    Entry c N t r (run a b z d) e := by
  induction d generalizing e n with
  | leaf => cases h; exact g
  | fork _ _ f k =>
    cases h with
    | left u => exact .left (f bnd u)
    | right v u => exact .right (by omega) v (k (by omega) u)

theorem split (h : Entry c N t r (p ⋄ a) e) (pos : r.length < e.length) :
    Entry c N t r p (a::e) ∨ ∃ s n, n ≤ N ∧ Pass c p a e s n ∧ Entry c N t r a s := by
  cases h with
  | hit => exact False.elim (Nat.lt_irrefl _ pos)
  | left g => exact .inl g
  | right l u g => exact .inr ⟨_,_,l,u,g⟩

theorem more (v : r.length < e.length) (a : Raw) : r.length < (a::e).length :=
  Nat.lt_succ_of_lt v

theorem first {v w : Raw} (v₀ : Entry c N t r (v ⋄ w) e) :
    (v ⋄ w = t ∧ e = r) ∨
    (Entry c N t r v (w::e) ∨ ∃ s n, n ≤ N ∧ Pass c v w e s n ∧ Entry c N t r w s) := by
  cases v₀ with
  | hit => exact .inl ⟨rfl,rfl⟩
  | left g => exact .inr (.inl g)
  | right l u g => exact .inr (.inr ⟨_,_,l,u,g⟩)

theorem add (pos : r.length ≤ e.length) (a : Raw) : r.length < (a::e).length := Nat.lt_succ_of_le pos

/-- Carry an entry through any head contraction. At zero gain the
whole current operator may already be the selected occurrence. -/
theorem advance (d : Step c p q) (h : Entry c N t r p e) (pos : r.length ≤ e.length) :
    (p = t ∧ e = r) ∨ Entry c N t r q e := by
  induction d generalizing e with
  | k =>
    rcases first h with s | h
    · exact .inl s
    right
    rcases h with h | ⟨_,_,_,p,_⟩
    · rcases split h (add pos _) with h | ⟨_,_,bnd,p,u⟩
      · cases h with
        | hit => exact (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_succ _) pos)).elim
      cases p with
      | step y => cases y
      | k => exact u
    cases p with | step y => exact (stuckK y).elim
  | u =>
    rcases first h with s | h
    · exact .inl s
    right
    rcases h with h | ⟨_,_,bnd,p,u⟩
    · rcases split h (add pos _) with h | ⟨_,_,bnd,p,u⟩
      · rcases split h (more (add pos _) _) with h | ⟨_,_,bnd,p,u⟩
        · cases h with
          | hit => exact (Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_succ _)
              (Nat.le_trans (Nat.le_succ _) pos))).elim
        cases p with
        | step y => cases y
        | u w => exact enter (Nat.le_of_succ_le bnd) w u
      cases p with
      | step y => exact (nu y).elim
      | one w => exact enter (Nat.le_of_succ_le bnd) w u
    cases p with
    | step y => exact (stuckU y).elim
    | two w => exact enter (Nat.le_of_succ_le bnd) w u
  | @left _ _ a y ih =>
    rcases first h with s | h
    · exact .inl s
    right
    rcases h with h | ⟨_,_,bnd,p,u⟩
    · have i := add pos a
      rcases ih h (Nat.le_of_lt i) with ⟨_,eq⟩ | w
      · rw [eq] at i; exact False.elim (Nat.lt_irrefl _ i)
      exact .left w
    obtain ⟨_,rfl,w⟩ := needed y p
    exact .right (Nat.le_of_succ_le bnd) w u

/-- Strict containment in the original applicative syntax. -/
inductive Below (t : Raw) : Raw → Prop
  | left0 {a : Raw} : Below t (t ⋄ a)
  | right0 {p : Raw} : Below t (p ⋄ t)
  | left {p a : Raw} : Below t p → Below t (p ⋄ a)
  | right {p a : Raw} : Below t a → Below t (p ⋄ a)

theorem location (h : Entry c N t r p e) : (p = t ∧ e = r) ∨ Below t p := by
  induction h with
  | hit => exact .inl ⟨rfl,rfl⟩
  | left _ ih =>
    rcases ih with ⟨rfl,_⟩ | g
    · exact .inr .left0
    exact .inr (.left g)
  | right _ _ _ ih =>
    rcases ih with ⟨rfl,_⟩ | g
    · exact .inr .right0
    exact .inr (.right g)

theorem stored (h : Entry c N t r p e) (pos : r.length < e.length) (u : Path c p q) :
    Below t q := by
  induction u with
  | done =>
    rcases location h with ⟨_,rfl⟩ | g
    · exact False.elim (Nat.lt_irrefl _ pos)
    exact g
  | more d _ ih =>
    rcases advance d h (Nat.le_of_lt pos) with ⟨_,rfl⟩ | w
    · exact False.elim (Nat.lt_irrefl _ pos)
    exact ih w

theorem larger (h : Below t p) : sizeOf t < sizeOf p := by
  induction h <;> simp only [Raw.ap.sizeOf_spec] <;> omega

theorem in_pass (h : Pass c p t e r i) (pos : r.length < e.length)
    (u : Path c (p ⋄ t) q) : Below t q :=
  stored (.right (Nat.le_refl _) h .hit) pos u

theorem no_gain (u : Path c (p ⋄ t) t) (h : Pass c p t e r i) :
    e.length ≤ r.length :=
  Nat.le_of_not_gt (fun pos => Nat.lt_irrefl _ (larger (in_pass h pos u)))

open SingleRightForm SingleRightTrack

theorem linked (h : Pass rule t (Q t) e s i) (g : Pass rule t t s r j)
    (pos : r.length < e.length) (v : Path rule (R t) p) : Below t p :=
  stored (N:=i+j) (.right (Nat.le_add_right _ _) h (.right (Nat.le_add_left _ _) g .hit)) pos v

/-- Contract head paths in operands before running the pass. This is
directed reduction, without changing what a pass selects. -/
inductive Shrink (c : Row) : Raw → Raw → Prop
  | k : Shrink c .k .k
  | u : Shrink c .u .u
  | name (i : V 2) : Shrink c (.name i) (.name i)
  | pair {f g x y} : Shrink c f g → Shrink c x y → Shrink c (f ⋄ x) (g ⋄ y)
  | step {f g x} : Step c f g → Shrink c g x → Shrink c f x

inductive Short (c : Row) : List Raw → List Raw → Prop
  | nil : Short c [] []
  | cons {x y l m} : Shrink c x y → Short c l m → Short c (x::l) (y::m)

theorem same (c : Row) (p : Raw) : Shrink c p p := by
  induction p with
  | k => exact .k
  | u => exact .u
  | name => exact .name _
  | ap _ _ h g => exact .pair h g

theorem sameList (c : Row) (l : List Raw) : Short c l l := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (same _ _) ih

theorem length (h : Short c e r) : e.length = r.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem pack (u : Path c p q) : Shrink c p q := by
  induction u with
  | done => exact same _ _
  | more m _ ih => exact .step m ih

variable {a' b' z' : Raw}

theorem row (d : Row) (x : Shrink c a a') (y : Shrink c b b') (w : Shrink c z z') :
    Shrink c (run a b z d) (run a' b' z' d) := by
  induction d with
  | leaf v => match v with
    | none => exact w
    | some none => exact y
    | some (some none) => exact x
  | fork _ _ l r => exact .pair l r

theorem oneU (h : Shrink c (.u ⋄ a) p') : ∃ x, p' = .u ⋄ x ∧ Shrink c a x := by
  cases h with
  | step m => exact (nu m).elim
  | pair y x =>
    cases y with
    | step m => cases m
    | u => exact ⟨_,rfl,x⟩

theorem twoU (h : Shrink c (.u ⋄ a ⋄ b) p') :
    ∃ x y, p' = .u ⋄ x ⋄ y ∧ Shrink c a x ∧ Shrink c b y := by
  cases h with
  | step m => exact (stuckU m).elim
  | pair f y =>
    obtain ⟨_,rfl,x⟩ := oneU f
    exact ⟨_,_,rfl,x,y⟩

theorem sync (d : Step c p q) (h : Shrink c p p') :
    Shrink c q p' ∨ ∃ v, Step c p' v ∧ Shrink c q v := by
  induction d generalizing p' with
  | @left _ _ x s ih =>
    cases h with
    | step m g => cases SingleSuffix.unique (.left s) m; exact .inl g
    | pair f g =>
      rcases ih f with v | ⟨_,s',v⟩
      · exact .inl (.pair v g)
      exact .inr ⟨_,.left s',.pair v g⟩
  | k =>
    cases h with
    | step m g => cases SingleSuffix.unique .k m; exact .inl g
    | pair f _ =>
      cases f with
      | step s => exact (stuckK s).elim
      | pair g y =>
        cases g with
        | step s => cases s
        | k => exact .inr ⟨_,.k,y⟩
  | u =>
    cases h with
    | step m g => cases SingleSuffix.unique .u m; exact .inl g
    | pair f y =>
      obtain ⟨_,_,rfl,g,w⟩ := twoU f
      exact .inr ⟨_,.u,row _ g w y⟩

def Smaller (c : Row) (N : Nat) := ∀ {p t e r i p' t' e'}, i < N → Pass c p t e r i →
  Shrink c p p' → Shrink c t t' → Short c e e' →
  ∃ s j, Pass c p' t' e' s j ∧ Short c r s ∧ j≤i

theorem walk {N : Nat} {v₀ : V 3} (ih : Smaller c N) (bound : n<N)
    (h : Walk c a b z d v₀ e r n) (x : Shrink c a a') (y : Shrink c b b') (w : Shrink c z z')
    (es : Short c e e') : ∃ s j, Walk c a' b' z' d v₀ e' s j ∧ Short c r s ∧ j≤n := by
  induction d generalizing e r n e' with
  | leaf =>
    cases h
    exact ⟨_,_,.here,es,Nat.le_refl _⟩
  | fork _ _ l g =>
    cases h with
    | left h =>
      obtain ⟨_,_,h',ss,l₁⟩ := l bound h (.cons (row _ x y w) es)
      exact ⟨_,_,.left h',ss,l₁⟩
    | right f h =>
      obtain ⟨_,_,f',s,l₂⟩ := ih (by omega) f (row _ x y w) (row _ x y w) es
      obtain ⟨_,_,h',ss,l₁⟩ := g (by omega) h s
      exact ⟨_,_,.right f' h',ss,by omega⟩

theorem shortPass (h : Pass c p t e r n) (f : Shrink c p p') (v : Shrink c t t')
    (es : Short c e e') : ∃ s j, Pass c p' t' e' s j ∧ Short c r s ∧ j≤n := by
  induction n using Nat.strongRecOn generalizing p t e r p' t' e' with
  | ind n ih =>
    have smaller : Smaller c n := fun b h p y e => ih _ b h p y e
    cases h with
    | step d g =>
      rcases sync d f with w | ⟨_,d',w⟩
      · obtain ⟨_,_,u,s,l⟩ := smaller (by omega) g w v es
        exact ⟨_,_,u,s,Nat.le_succ_of_le l⟩
      obtain ⟨_,_,g',l,k⟩ := smaller (by omega) g w v es
      exact ⟨_,_,.step d' g',l,by omega⟩
    | k =>
      cases f with
      | step d => cases d
      | k =>
        cases es with
        | cons _ s => exact ⟨_,_,.k,s,Nat.le_refl _⟩
    | u g =>
      cases f with
      | step d => cases d
      | u =>
        cases es with
        | cons y zs =>
          cases zs with
          | cons w s =>
            obtain ⟨_,_,v',l,k⟩ := walk smaller (by omega) g v y w s
            exact ⟨_,_,.u v',l,by omega⟩
    | one g =>
      obtain ⟨_,rfl,x⟩ := oneU f
      cases es with
      | cons w s =>
        obtain ⟨_,_,v',l,k⟩ := walk smaller (by omega) g x v w s
        exact ⟨_,_,.one v',l,by omega⟩
    | two g =>
      obtain ⟨_,_,rfl,x,y⟩ := twoU f
      obtain ⟨_,_,v',l,k⟩ := walk smaller (by omega) g x y v es
      exact ⟨_,_,.two v',l,by omega⟩

theorem transport (h : Pass c p t e r n) (f : Shrink c p p') (v : Shrink c t t')
    (es : Short c e e') : ∃ s j, Pass c p' t' e' s j ∧ Short c r s := by
  obtain ⟨_,_,g,y,_⟩ := shortPass h f v es
  exact ⟨_,_,g,y⟩

theorem returns (u : Path rule (Q t) t)
    (h : Pass rule t (Q t) e s i) (g : Pass rule t t s r j) : e.length ≤ r.length := by
  obtain ⟨_,_,f,w⟩ := transport h (same _ _) (pack u) (sameList _ _)
  have l := no_gain u f
  rw [← length w] at l
  exact Nat.le_trans l (no_gain u g)

theorem equal_or_stored (h : Entry c N t r p e) (b : r.length ≤ e.length)
    (u : Path c p q) : Path c p t ∨ Below t q := by
  induction u with
  | done =>
    rcases location h with ⟨rfl,_⟩ | g
    · exact .inl .done
    exact .inr g
  | more d _ ih =>
    rcases advance d h b with ⟨rfl,_⟩ | w
    · exact .inl .done
    exact (ih w).imp_left (.more d)

/-- Every head reduct of the square still stores the raw input strictly.
In particular the right child cannot be returned unchanged. -/
theorem square (h : Pass rule t (Q t) e s i) (g : Pass rule t t s r j)
    (pos : r.length < e.length) (b : r.length ≤ s.length)
    (v : Path rule (Q t) p) : Below t p := by
  rcases equal_or_stored (.right (Nat.le_refl _) g .hit) b v with u | y
  · exact False.elim (Nat.not_le_of_gt pos (returns u h g))
  exact y

/-- This necessary condition does not presume a least cost and retains
the same input for both universal quantifiers. -/
theorem necessary (h : Complete (LastBlock.basis rule)) :
    ∃ t, SingleTimeBase.Live rule t ∧ ¬SingleRightFilter.Guard t ∧
      (∀ q, Path rule (Q t) q → Below t q) ∧
      (∀ w, Path rule (R t) w → Below t w) := by
  obtain ⟨_,t,_,_,_,_,_,_,_,_,p,g,a,pos,_,s,_,le,_,sp⟩ := SingleRightEvent.necessary h
  exact ⟨t,⟨_,_,a⟩,SingleRightFilter.avoid sp (by omega),
    fun _ => square p g pos s,fun _ => linked p g pos⟩

/-- Any common preliminary contraction of t can be used for the two
strict containment tests. Transport the actual intermediate stack. -/
theorem prepared (h : Pass rule t (Q t) e s i) (g : Pass rule t t s r j)
    (pos : r.length < e.length) (b : r.length ≤ s.length) (d : Shrink rule t t') :
    (∀ q, Path rule (Q t') q → Below t' q) ∧ (∀ w, Path rule (R t') w → Below t' w) := by
  obtain ⟨_,_,h',x⟩ := transport h d (.pair d d) (sameList _ _)
  obtain ⟨_,_,g',y⟩ := transport g d d x
  rw [length y] at pos b
  rw [length x] at b
  exact ⟨fun _ => square h' g' pos b,fun _ => linked h' g' pos⟩

/-- A single failed test, on either term and after any one preparation
of each proposed t, would suffice to rule out a closed basis. The premise
is a separate obligation. -/
theorem refute
    (test : ∀ t, Live rule t → ¬SingleRightFilter.Guard t →
      ∃ x v, Shrink rule t x ∧ (Path rule (Q x) v ∨ Path rule (R x) v) ∧ ¬Below x v) :
    ¬Complete (LastBlock.basis rule) := by
  intro h
  obtain ⟨_,t,_,_,_,_,_,_,_,_,p,g,a,pos,_,s,_,le,_,sp⟩ := SingleRightEvent.necessary h
  obtain ⟨_,_,d,u,no⟩ := test t ⟨_,_,a⟩ (SingleRightFilter.avoid sp (by omega))
  have v := prepared p g pos s d
  exact no (u.elim (v.1 _) (v.2 _))

/-- A positive pair at K. No origin inside this K can supply the X,
even though the two remaining arguments send it to bare X. -/
theorem external :
    Pass rule .k (Q .k) [.k,.k,X,.k] [.k,X,.k] 1 ∧
    Pass rule .k .k [.k,X,.k] [X,.k] 1 ∧
    Step rule (.k ⋄ X ⋄ .k) X ∧ ¬Live rule .k :=
  ⟨.k,.k,.k,noK⟩

end FrontierResearch.SingleLinked1215

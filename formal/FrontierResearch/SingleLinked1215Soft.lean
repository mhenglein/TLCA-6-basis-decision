import FrontierResearch.SingleLinked1215CycleK

/-! Operational preparation of the operator, operand and stack of a pass.
Retain the chosen occurrence, the exact output up to preparation and a cost bound. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open TriadRows (Row)
variable {d : Row} {p' t' : Raw} {e' : List Raw}

/-- An operational simplification. The drop clause concerns what
the head can do when supplied, and asserts no equation of terms. -/
inductive Soft : Raw → Raw → Prop
  | k : Soft .k .k
  | u : Soft .u .u
  | name (i : V 2) : Soft (.name i) (.name i)
  | pair {f g x y} : Soft f g → Soft x y → Soft (f ⋄ x) (g ⋄ y)
  | step {f g x} : Step rule f g → Soft g x → Soft f x
  | drop {a b t : Raw} : KForm b → Soft a t → Soft (.u ⋄ a ⋄ b) t

inductive SoftList : List Raw → List Raw → Prop
  | nil : SoftList [] []
  | cons {x y : Raw} {l m : List Raw} : Soft x y → SoftList l m → SoftList (x::l) (y::m)

theorem softRefl (p : Raw) : Soft p p := by
  induction p with
  | k => exact .k
  | u => exact .u
  | name => exact .name _
  | ap _ _ h g => exact .pair h g

theorem softId (l : List Raw) : SoftList l l := by
  induction l with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (softRefl _) ih

theorem softLen (h : SoftList e r) : e.length = r.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem softPack (u : Path rule p q) : Soft p q := by
  induction u with
  | done => exact softRefl _
  | more m _ ih => exact .step m ih

theorem softPath (v : Path rule p q) (f : Soft q t) : Soft p t := by
  induction v with
  | done => exact f
  | more d _ ih => exact .step d (ih f)

variable {a' b' z' : Raw}

theorem softRow (d : Row) (x : Soft a a') (y : Soft b b') (w : Soft z z') :
    Soft (run a b z d) (run a' b' z' d) := by
  induction d with
  | leaf v => match v with
    | none => exact w
    | some none => exact y
    | some (some none) => exact x
  | fork _ _ l r => exact .pair l r

theorem softU (h : Soft (.u ⋄ a) p') : ∃ x, p' = .u ⋄ x ∧ Soft a x := by
  cases h with
  | step m => exact (nu m).elim
  | pair y x =>
    cases y with
    | step m => cases m
    | u => exact ⟨_,rfl,x⟩

theorem softTwo (h : Soft (.u ⋄ a ⋄ b) p') :
    KForm b ∧ Soft a p' ∨ ∃ x y, p' = .u ⋄ x ⋄ y ∧ Soft a x ∧ Soft b y := by
  cases h with
  | step m => exact (stuckU m).elim
  | pair f y =>
    obtain ⟨_,rfl,x⟩ := softU f
    exact .inr ⟨_,_,rfl,x,y⟩
  | drop form v => exact .inl ⟨form,v⟩

theorem softSync (d : Step rule p q) (h : Soft p p') :
    Soft q p' ∨ ∃ v, Step rule p' v ∧ Soft q v := by
  induction d generalizing p' with
  | @left _ _ x s ih =>
    cases h with
    | step m g => cases SingleSuffix.unique (.left s) m; exact .inl g
    | drop => exact (nu s).elim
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
      rcases softTwo f with ⟨form,d⟩|⟨_,_,rfl,g,w⟩
      · exact .inl (softPath (SingleArity.trans (SingleSuffix.left (formActs form _) _)
          (.more .k .done)) (.pair d y))
      exact .inr ⟨_,.u,softRow _ g w y⟩

def SoftSmaller (N : Nat) := ∀ {p t e r i p' t' e'}, i < N → Pass rule p t e r i →
  Soft p p' → Soft t t' → SoftList e e' →
  ∃ s j, Pass rule p' t' e' s j ∧ SoftList r s ∧ j≤i

theorem softWalk {N : Nat} {v₀ : V 3} (ih : SoftSmaller N) (bound : n<N)
    (h : Walk rule a b z d v₀ e r n) (x : Soft a a') (y : Soft b b') (w : Soft z z')
    (es : SoftList e e') : ∃ s j, Walk rule a' b' z' d v₀ e' s j ∧ SoftList r s ∧ j≤n := by
  induction d generalizing e r n e' with
  | leaf =>
    cases h
    exact ⟨_,_,.here,es,Nat.le_refl _⟩
  | fork _ _ l g =>
    cases h with
    | left h =>
      obtain ⟨_,_,h',ss,l₁⟩ := l bound h (.cons (softRow _ x y w) es)
      exact ⟨_,_,.left h',ss,l₁⟩
    | right f h =>
      obtain ⟨_,_,f',s,l₂⟩ := ih (by omega) f (softRow _ x y w) (softRow _ x y w) es
      obtain ⟨_,_,h',ss,l₁⟩ := g (by omega) h s
      exact ⟨_,_,.right f' h',ss,by omega⟩

theorem softPass (h : Pass rule p t e r n) (f : Soft p p') (v : Soft t t')
    (es : SoftList e e') : ∃ s j, Pass rule p' t' e' s j ∧ SoftList r s ∧ j≤n := by
  induction n using Nat.strongRecOn generalizing p t e r p' t' e' with
  | ind n ih =>
    have smaller : SoftSmaller n := fun b h p y e => ih _ b h p y e
    cases h with
    | step d g =>
      rcases softSync d f with w | ⟨_,d',w⟩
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
            obtain ⟨_,_,v',l,k⟩ := softWalk smaller (by omega) g v y w s
            exact ⟨_,_,.u v',l,by omega⟩
    | one g =>
      obtain ⟨_,rfl,x⟩ := softU f
      cases es with
      | cons w s =>
        obtain ⟨_,_,v',l,k⟩ := softWalk smaller (by omega) g x v w s
        exact ⟨_,_,.one v',l,by omega⟩
    | two g =>
      rcases softTwo f with ⟨g',d⟩|⟨_,_,rfl,x,y⟩
      · cases casesPass (.two g) with
        | step d => exact (stuckU d).elim
        | endBlock p _ => exact (excludes ⟨_,formActs g' _⟩ p).elim
        | inner u w =>
          obtain ⟨_,eq⟩ := formPeel g' u
          cases eq
          obtain ⟨_,_,w',s,l⟩ := smaller (by omega) w d v es
          exact ⟨_,_,w',s,by omega⟩
      obtain ⟨_,_,v',l,k⟩ := softWalk smaller (by omega) g x y v es
      exact ⟨_,_,.two v',l,by omega⟩

end FrontierResearch.SingleLinked1215

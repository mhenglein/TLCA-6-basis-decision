import FrontierResearch.SingleJoint

/-! Give each parameter occurrence its own name. A renaming back to
the original parameters keeps all the primitive leaves unchanged. -/
namespace FrontierResearch.SingleFresh
open T Consume
open TriadRows (Row)
open LastBlock (basis)

inductive Thin (c : Row) {m : Nat} : (V m → Prop) → T m → Prop
  | name (i : V m) : Thin c (fun j => j = i) (var i)
  | atom {r : Rule} (h : r ∈ basis c) : Thin c (fun _ => False) (sub Empty.elim r.term)
  | ap {p q : T m} {s t : V m → Prop} :
      Thin c s p → Thin c t q → (∀ i, s i → t i → False) →
      Thin c (fun i => s i ∨ t i) (p ⬝ q)

def joined (l : V i → V m) (r : V j → V m) :=
  Function.Injective l ∧ Function.Injective r ∧ (∀ a b, l a ≠ r b) ∧
    (∀ z, (∃ a, l a = z) ∨ (∃ b, r b = z))

theorem join (f : V i → V n) (g : V j → V n) :
    ∃ m, ∃ l : V i → V m, ∃ r : V j → V m, ∃ h : V m → V n,
      joined l r ∧ (∀ a, h (l a) = f a) ∧ (∀ b, h (r b) = g b) := by
  induction i with
  | zero =>
    refine ⟨j,Empty.elim,id,g,⟨?_,fun _ _ h => h,?_,fun z => .inr ⟨z,rfl⟩⟩,?_,fun _ => rfl⟩
    all_goals intro i; cases i
  | succ i ih =>
    obtain ⟨m,l,r,h,⟨il,ir,ne,sur⟩,a,b⟩ := ih (fun v => f (some v))
    let R : V j → V (m+1) := fun v => some (r v)
    let H : V (m+1) → V n
      | none => f none
      | some x => h x
    refine ⟨m+1,up l,R,H,⟨?_,?_,?_,?_⟩,?_,b⟩
    · intro u v e
      cases u <;> cases v <;> simp only [up,Option.map] at e
      · rfl
      · contradiction
      · contradiction
      · exact congrArg some (il (Option.some.inj e))
    · exact fun _ _ e => ir (Option.some.inj e)
    · intro u v e
      cases u with
      | none => contradiction
      | some q => exact ne q v (Option.some.inj e)
    · intro z
      cases z with
      | none => exact .inl ⟨none,rfl⟩
      | some w =>
        rcases sur w with ⟨q,rfl⟩ | ⟨q,rfl⟩
        · exact .inl ⟨some q,rfl⟩
        · exact .inr ⟨q,rfl⟩
    · intro x
      cases x with
      | none => rfl
      | some y => exact a y

def image (f : V m → V n) (s : V m → Prop) := fun i => ∃ j, s j ∧ f j = i

theorem closed (a : T 0) (f : V n → V m) :
    ren f (sub Empty.elim a) = sub Empty.elim a := by
  erw [Parallel.ren_sub]
  congr 1
  funext i
  cases i

theorem rename {p : T n} {s : V n → Prop} (a : Thin c s p) {f : V n → V m} (v : Function.Injective f) :
    Thin c (image f s) (ren f p) := by
  induction a with
  | name i =>
    have e : image f (fun j => j = i) = fun k => k = f i := by
      funext k
      apply propext
      exact ⟨fun ⟨_,rfl,q⟩ => q.symm,fun q => ⟨i,rfl,q.symm⟩⟩
    rw [e]
    exact .name _
  | @atom r a =>
    have e : image f (fun _ => False) = fun _ => False := by
      funext i
      exact propext ⟨fun ⟨_,h,_⟩ => h,fun h => h.elim⟩
    rw [e,closed]
    exact .atom a
  | @ap p q s t _ _ d g h =>
    have e : image f (fun i => s i ∨ t i) = fun i => image f s i ∨ image f t i := by
      funext i
      apply propext
      constructor
      · rintro ⟨j,u|w,x⟩
        · exact .inl ⟨_,u,x⟩
        · exact .inr ⟨_,w,x⟩
      · rintro (⟨j,u,x⟩ | ⟨j,u,x⟩)
        · exact ⟨_,.inl u,x⟩
        · exact ⟨_,.inr u,x⟩
    rw [e]
    refine .ap g h ?_
    rintro i ⟨j,u,rfl⟩ ⟨k,w,z⟩
    exact d j u (v z ▸ w)

theorem fresh {a : T n} (g : Tree (basis c) a) :
    ∃ m, ∃ p : T m, ∃ s : V m → Prop, ∃ r : V m → V n,
      Thin c s p ∧ (∀ i, s i) ∧ ren r p = a := by
  induction g with
  | name i =>
    refine ⟨1,var none,_,fun _ => i,.name _,?_,rfl⟩
    intro j
    match j with
    | none => rfl
  | @atom r mem =>
    exact ⟨0,_,_,Empty.elim,.atom mem,(fun i => nomatch i),closed _ _⟩
  | ap _ _ x y =>
    obtain ⟨i,p,l,f,hp,lp,rfl⟩ := x
    obtain ⟨j,q,r,g,hq,rq,rfl⟩ := y
    obtain ⟨m,u,v,h,⟨iu,iv,ne,sur⟩,a,b⟩ := join f g
    refine ⟨m,_,_,h,.ap (rename hp iu) (rename hq iv) ?_,?_,?_⟩
    · rintro z ⟨x,_,rfl⟩ ⟨y,_,e⟩
      exact ne x y e.symm
    · intro z
      rcases sur z with ⟨x,rfl⟩ | ⟨y,rfl⟩
      · exact .inl ⟨x,lp x,rfl⟩
      · exact .inr ⟨y,rq y,rfl⟩
    · rw [ren,Parallel.ren_ren,Parallel.ren_ren,funext a,funext b]

end FrontierResearch.SingleFresh

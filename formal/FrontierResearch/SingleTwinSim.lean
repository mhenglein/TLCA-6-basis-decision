import FrontierResearch.SingleCycleLists

/-! Replace selected copies by terms that expose a designated head. -/
namespace FrontierResearch.SingleTwinSim
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (last basis feed)
open SingleShape (Block dot)
open SingleShadowSquare (square node)
open SingleShadowRho (rho)
open SingleYield (ap lift)
variable {c d : Row} {a b t z p q x y W f p' q' a' b' t' z' : Raw}
variable {e r s l : List Raw} {i j k n m h N : Nat}
variable {P Q : List Block} {w : Block}

def Stop (c : Row) (W p : Raw) := ∃ l, Path c p (stack W l)

theorem stop (h : Stop c W p) (a : Raw) : Stop c W (p ⋄ a) := by
  obtain ⟨l,v⟩ := h
  exact ⟨l++[a],by rw [stack_append]; exact ap v _⟩

theorem restore (s : Step c p q) (g : Stop c W q) : Stop c W p := by
  obtain ⟨l,v⟩ := g
  exact ⟨_,.more s v⟩

theorem pack (a : On c p e n) : On c (stack p e) [] n := by
  induction e generalizing p with
  | nil => exact a
  | cons _ _ ih => exact ih (.left a)

theorem advance (a : On c p [] n) (v : Path c p q) :
    ∃ i, i≤n ∧ On c q [] i := by
  induction v generalizing n with
  | done => exact ⟨_,Nat.le_refl _,a⟩
  | more s _ ih =>
    obtain ⟨_,rfl,g⟩ := take s a
    obtain ⟨i,h,t⟩ := ih g
    exact ⟨_,Nat.le_succ_of_le h,t⟩

theorem repeatHead (s : Step c p q) (v : Stop c W q)
    (u : Path c W p) (a : On c (stack W e) [] n) : False := by
  obtain ⟨r,v⟩ := v
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    obtain ⟨_,j,g⟩ := advance a (lift u e)
    obtain ⟨_,rfl,t⟩ := take (stack_step s _) g
    obtain ⟨_,l,h⟩ := advance t (lift v e)
    rw [← stack_append] at h
    exact ih _ (by omega) h

section
inductive Sim (c : Row) (W : Raw) : Raw → Raw → Prop
  | held {p q : Raw} : Stop c W q → Sim c W p q
  | k : Sim c W .k .k
  | u : Sim c W .u .u
  | name (i : V 2) : Sim c W (.name i) (.name i)
  | pair {p q x y : Raw} : Sim c W p x → Sim c W q y → Sim c W (p ⋄ q) (x ⋄ y)
end

theorem ident (p : Raw) : Sim c W p p := by
  induction p with
  | name => exact .name _
  | k => exact .k
  | u => exact .u
  | ap _ _ a b => exact .pair a b

theorem substRow (d : Row) (ma : Sim c W a a') (v : Sim c W b b') (f : Sim c W z z') :
    Sim c W (run a b z d) (run a' b' z' d) := by
  induction d with
  | leaf i => match i with
    | none => exact f
    | some none => exact v
    | some (some none) => exact ma
  | fork _ _ e g => exact .pair e g

theorem splitU (h : Sim c W (.u ⋄ a ⋄ b) p) :
    Stop c W p ∨ ∃ a' b', p = .u ⋄ a' ⋄ b' ∧ Sim c W a a' ∧ Sim c W b b' := by
  cases h with
  | held s => exact .inl s
  | pair t b =>
    cases t with
    | held s => exact .inl (stop s _)
    | pair tag a =>
      cases tag with
      | held s => exact .inl (stop (stop s _) _)
      | u => exact .inr ⟨_,_,rfl,a,b⟩

theorem matchStep (s : Step c p q) (h : Sim c W p p') :
    Stop c W p' ∨ ∃ q', Step c p' q' ∧ Sim c W q q' := by
  induction s generalizing p' with
  | left _ ih =>
    cases h with
    | held v => exact .inl v
    | pair x y =>
      rcases ih x with v|⟨_,g,t⟩
      · exact .inl (stop v _)
      exact .inr ⟨_,.left g,.pair t y⟩
  | k =>
    cases h with
    | held v => exact .inl v
    | pair x _ =>
      cases x with
      | held v => exact .inl (stop v _)
      | pair tag a =>
        cases tag with
        | held v => exact .inl (stop (stop v _) _)
        | k => exact .inr ⟨_,.k,a⟩
  | u =>
    cases h with
    | held v => exact .inl v
    | pair x y =>
      rcases splitU x with v|⟨_,_,rfl,a₁,w⟩
      · exact .inl (stop v _)
      exact .inr ⟨_,.u,substRow _ a₁ w y⟩

theorem cannot (v : Stop c (p ⋄ p) p) (a : On c p e n) : False := by
  obtain ⟨l,g⟩ := v
  generalize eq : stack (p ⋄ p) l = x at g
  cases g with
  | done =>
    have h := congrArg SingleArity.arity eq
    rw [SingleArity.shape,SingleArity.arity] at h
    omega
  | more s u =>
    subst x
    exact repeatHead s ⟨p::l,u⟩ .done (pack a)

end FrontierResearch.SingleTwinSim

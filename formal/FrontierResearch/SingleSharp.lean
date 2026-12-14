import FrontierResearch.SingleUniform

/-! Compare open linear tests with one older name and two or three
fresh inputs. Doubling t defeats each three-leaf test of this form. -/
namespace FrontierResearch.SingleSharp
open T SingleWire SingleFour
open Consume (Tree)
open TriadRows (Row kr)
open SingleDecision (copies)
open LastBlock (basis)
open SingleTest (a b x y goal)

def Four (c : Row) :=
  ∃ p : T 1, Tree (basis c) p ∧ Conv (wk (wk (wk p)) ⬝ b ⬝ y ⬝ x) goal

theorem weaken {p : T n} (t : Tree (basis c) p) : Tree (basis c) (wk p) := by
  induction t with
  | name => exact .name _
  | atom h =>
    rw [RankOpen.closed]
    exact .atom h
  | ap _ _ v w => exact .ap v w

theorem four_test (c : Row) : Complete (basis c) ↔ Four c := by
  constructor
  · intro h
    obtain ⟨q,t,e⟩ := h SingleTest.linear
    refine ⟨_,.ap (Consume.from_closed t) (Tree.name (d := 1) none),?_⟩
    change Conv (wk (wk (wk (sub Empty.elim q))) ⬝ a ⬝ b ⬝ y ⬝ x) _
    rw [RankOpen.closed,RankOpen.closed,RankOpen.closed]
    exact SingleTest.apply_linear e
  · rintro ⟨p,h,e⟩
    exact (SingleUniform.one_test c).mpr ⟨_,.ap (weaken h) (Tree.name (d := 2) none),e⟩

def linear (m : Row) := count false m = 1 ∧ count true m = 1 ∧ copies m = 1

def Three (c m : Row) :=
  ∃ p : T 1, Tree (basis c) p ∧ Conv (wk (wk p) ⬝ Cancel.f ⬝ Cancel.x) m.term

def dup : Row → Row
  | .leaf (some (some none)) => .fork kr kr
  | .leaf i => .leaf i
  | .fork a b => .fork (dup a) (dup b)

theorem double (m : Row) : count false (dup m) = 2 * count false m ∧
    count true (dup m) = count true m ∧ copies (dup m) = copies m := by
  induction m with
  | leaf i => match i with
    | none | some none | some (some none) => exact ⟨rfl,rfl,rfl⟩
  | fork _ _ a b =>
    simp only [dup,count,copies,a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,Nat.mul_add]
    exact ⟨trivial,trivial,trivial⟩

theorem body (m : Row) :
    Conv (sub (cons Cancel.x (cons Cancel.f (cons (k ⬝ Cancel.g) Empty.elim)))
      (dup m).term) m.term := by
  induction m with
  | leaf i => match i with
    | none | some none => exact .refl _
    | some (some none) => exact k_two _ _
  | fork _ _ a b => exact .ap a b

theorem fake (m : Row) : Three (dup m) m := by
  have t : Tree (basis (dup m)) (u (n := 1) (dup m)) := .atom (.head _)
  have w : Tree (basis (dup m)) (k : T 1) := .atom (.tail _ (.head _))
  refine ⟨_,.ap t (.ap w (Tree.name (d := 1) none)),?_⟩
  change Conv (wk (wk (u (n := 1) (dup m))) ⬝ (k ⬝ Cancel.g) ⬝ Cancel.f ⬝ Cancel.x) _
  unfold u
  rw [RankOpen.closed,RankOpen.closed]
  exact (Conv.ap (RankPack.two (dup m).term _ _) (.refl _)).trans
    ((Conv.beta (dup m).term Cancel.x (cons Cancel.f (cons (k ⬝ Cancel.g) Empty.elim))).trans
      (body m))

theorem sharp (h : linear m) :
    ∃ c, early c ∧ Three c m ∧ ¬ Complete (basis c) := by
  obtain ⟨a,b,x⟩ := h
  obtain ⟨v,w,z⟩ := double m
  rw [a] at v
  have e : early (dup m) := ⟨z.trans x,.inl ⟨v,w.trans b⟩⟩
  refine ⟨_,e,fake m,fun h => ?_⟩
  rw [SingleAll.earlier e h] at v
  cases v

end FrontierResearch.SingleSharp

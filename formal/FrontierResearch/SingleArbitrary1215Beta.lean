import FrontierResearch.SingleArbitrary1215Promise
import FrontierResearch.HaltCost

/-! Directed beta reductions. A Strict reduction starts with a weak head move. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)
open T Parallel Head
open HaltCost (Strict)
variable {n : Nat} {m : CL} {g a b d p q s t x y : T n}

theorem betaMap (n : Nat) : Compatible T.ap T.ap (@Steps n) := ⟨Steps.app⟩

theorem convMap (n : Nat) : Compatible T.ap T.ap (@Conv n) := ⟨Conv.ap⟩

theorem rawMap (c : Row) (a b z : SingleTrace.Raw) :
    Compatible (@Body.fork 3) T.ap
      (fun d t => Steps (SingleTrace.interp c (SingleTrace.run a b z d)) t) :=
  ⟨fun h g => h.app g⟩

theorem rawPath {c : Row} {r v : SingleTrace.Raw} (h : SingleTrace.Path c r v) :
    Steps (SingleTrace.interp c r) (SingleTrace.interp c v) := by
  induction h with
  | done => exact .refl _
  | more a _ ih =>
    obtain ⟨_,p⟩ := SingleTrace.simulate a
    exact p.path.steps.trans ih

theorem toSteps (h : Strict a b) : Steps a b := by
  obtain ⟨_,m,y⟩ := h
  exact .more m.step y

theorem startLeft (h : Strict a b) (v : Steps x y) : Strict (a ⬝ x) (b ⬝ y) := by
  obtain ⟨_,m,u⟩ := h
  exact ⟨_,.left m,u.app v⟩

theorem dropK (a b : T n) : Steps (k ⬝ a ⬝ b) a :=
  .more (Move.left (BinaryBridge.take (m := 0) (lam (var (some none))) Empty.elim a)).step
    (.more (BinaryBridge.take (m := 1) (var (some none)) (cons a Empty.elim) b).step (.refl _))

def feed (a : T n) : List (T n) → T n
  | [] => a
  | b::bs => feed (a ⬝ b) bs

theorem fill (v : Steps a b) (xs : List (T n)) : Steps (feed a xs) (feed b xs) := by
  induction xs generalizing a b with
  | nil => exact v
  | cons _ _ ih => exact ih (v.app (.refl _))

abbrev tw (i : Nat) : T n := tag T.ap k i

theorem removePad (xs : List (T n)) (z : T n) :
    Steps (feed (pad T.ap k xs.length z) xs) z := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (fill (dropK (pad T.ap k xs.length z) x) xs).trans ih

theorem reduceTag (xs : List (T n)) (j : Nat) :
    Steps (feed (tw (j+xs.length)) xs) (tw j) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (fill (dropK (tw (j+xs.length)) x) xs).trans ih

theorem selectFirst (a b : T n) : Steps (select T.ap k a b) a :=
  ((dropK (k ⬝ a) b).app (.refl _)).trans (dropK _ _)

theorem selectLast (a b : T n) : Steps (select T.ap (k ⬝ k) a b) b :=
  (fill (dropK k (k ⬝ k ⬝ a)) [b,k ⬝ k]).trans (dropK _ _)

def Acts (m : CL) (g : T n) := ∀ a t x, Strict (g ⬝ a ⬝ t ⬝ x) (expand T.ap m a t x)

def ruleTerm (m : CL) (n : Nat) := sub (n := n) Empty.elim (Rule.term ⟨3, body m⟩)

theorem bodyAction (m : CL) (a t x : T n) :
    sub (cons x (cons t (cons a Empty.elim))) (body m).term = expand T.ap m a t x := by
  let σ : V 3 → T n := cons x (cons t (cons a Empty.elim))
  have e : Compatible (@Body.fork 3) T.ap (fun r y => sub σ r.term = y) := by
    constructor
    intro p q r s h v
    rw [Body.term,sub,h,v]
  exact e.expand m (a := kr) (t := gr) (x := hole) rfl rfl rfl

theorem acts (m : CL) (n : Nat) : Acts m (ruleTerm m n) := by
  intro a t x
  rw [← bodyAction]
  open BinaryBridge in
    exact ⟨_,.left (.left (take (m := 0) (lam (lam (body m).term)) Empty.elim a)),
      .more (Move.left (take (m := 1) (lam (body m).term) (cons a Empty.elim) t)).step
        (.more (take (m := 2) (body m).term (cons t (cons a Empty.elim)) x).step (.refl _))⟩

theorem useU (h : Acts m g) (y v : T n) : Steps (use T.ap k g y v) y :=
  (toSteps (h y (tw 3) v)).trans <|
    ((reduceTag [front T.ap m (tw 3) v,tw 3,instruction T.ap (tw 3)] 0).app
      (.refl y) |>.app (.refl (field T.ap (tw 3)))).trans (dropK _ _)

theorem pickU (h : Acts m g) (a b : T n) : Steps (pick T.ap k g a b) a :=
  ((betaMap n).select (useU h k k) (.refl a) (.refl b)).trans (selectFirst _ _)

theorem pickK (a b : T n) : Steps (pick T.ap k k a b) b :=
  ((betaMap n).select ((dropK k (tw 3)).app (.refl k)) (.refl a) (.refl b)).trans (selectLast _ _)

end FrontierResearch.SingleArbitrary1215

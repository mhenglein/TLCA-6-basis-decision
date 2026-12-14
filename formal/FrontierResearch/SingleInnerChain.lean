import FrontierResearch.SingleInnerRank

/-! Two unspecified operands suffice in the storage law for equal-weight inner factors. -/
namespace FrontierResearch.SingleInnerChain
open T SingleWire SingleLength SingleList SingleInnerBase
open SingleShape (Block dot)
open SingleRetract (eval)
open SingleSeries (pad old_pad)
open SingleGrade (extra)
open LastBlock (basis)
variable {l f g : List Block} {q : Block} {x y a b p : T 1} {i j d : Nat}
open SingleInnerSave (Stored)
open SingleInnerDecode (Mixed)
open SingleInnerPrefix (put oldPut write)
open SinglePath (aligned)
open LastBlock (last)

def wt : Block → Nat
  | .leaf _ => 2
  | .fork (.leaf _) q => wt q + 3
  | .fork (.fork a b) _ => wt (.fork a b) + 1

inductive Chain (m : Nat) : Nat → Block → Prop
  | nil : Chain m 0 dot
  | cons {a b t h} : wt (.fork a b) = m → Chain m h t →
      Chain m (h+1) (.fork (.fork a b) t)

theorem parity (q : Block) (i : Bool) (h : aligned i (last q)) :
    wt q % 2 = if i then 0 else 1 := by
  induction q generalizing i with
  | leaf => rw [last,aligned] at h;subst i;rw [wt];decide
  | fork a b s t =>
    rw [last,aligned,Bool.and_eq_true] at h
    cases a with
    | leaf =>
      have e := t _ h.2
      rw [wt];cases i <;> simp only [Bool.not_false,Bool.not_true,↓reduceIte,
        Bool.false_eq_true] at * <;> omega
    | fork a c =>
      have e := s _ h.1
      rw [wt];cases i <;> simp only [Bool.not_false,Bool.not_true,↓reduceIte,
        Bool.false_eq_true] at * <;> omega

theorem mixed (c : Chain m (h+2) q) : Mixed q := by
  cases c with
  | @cons a b t _ e c =>
    cases c with
    | @cons p q z _ f _ =>
      intro i
      apply Bool.eq_false_iff.mpr
      intro v
      rw [last,aligned,Bool.and_eq_true] at v
      have u := parity _ _ v.1
      have g := v.2
      rw [last,aligned,Bool.and_eq_true] at g
      have w := parity _ _ g.1
      rw [e] at u
      rw [f] at w
      cases i <;> simp at u w <;> omega

def A (m : Nat) : T 1 := pad m k
def t (l : List Block) (m : Nat) (y : T 1) := box l (put l (A m)) y

theorem emit (l : List Block) (m : Nat) (y z : T 1) :
    Added (z ⬝ A m) 2 (t l m y ⬝ z) :=
  .push (.push (.same (.refl _)) (write _ _ _ _)) (openBox _ _ _ _)

theorem reaches (l : List Block) (m : Nat) (y : T 1) (s : Block) :
    Added (A m) (wt s+1) (eval (t l m y) s ⬝ A m) ∧
    (∀ a b, s = .fork a b → Added (A m) (wt s) (eval (t l m y) s)) := by
  induction s with
  | leaf =>
    refine ⟨?_,fun _ _ e => nomatch e⟩
    exact merge (i := 1) (j := 2) (extra (.same (.refl _)) _) (emit _ _ _ _)
  | fork a b x z =>
    suffices h : Added (A m) (wt (.fork a b)) (eval (t l m y) (.fork a b)) from
      ⟨extra h _,fun _ _ _ => h⟩
    cases a with
    | leaf => exact merge (i := wt b+1) (j := 2) z.1 (emit _ _ _ _)
    | fork p q => exact extra (x.2 p q rfl) _

theorem read (c : Chain m h q) (l : List Block) (y : T 1) :
    Conv (eval (t l m y) q) (pad h (t l m y)) := by
  induction c with
  | nil => exact .refl _
  | @cons a b _ _ e _ ih =>
    have r := (reaches l m y (.fork a b)).2 a b rfl
    rw [e] at r
    exact .ap (remove m 0 r) ih

theorem stored (c : Chain m h q) (l : List Block) : Stored l q h := by
  refine ⟨put l (A m),1,oldPut (old_pad _ (old_k _)),?_,read c l⟩
  exact fun _ _ => ⟨_,.push (.same (.refl _)) (.refl _),write _ _ _ _⟩

theorem complete (c : Chain m h q) (f g : List Block) (j : g.length+2 ≤ h) :
    Complete (basis (rule (f++q::g))) := by
  obtain ⟨d,rfl⟩ : ∃ d, h=d+2 := ⟨h-2,by omega⟩
  exact SingleInnerDecode.complete (stored c _) j (mixed c)

/-- A nonempty chain has a unique weight. -/
def scan (m : Nat) : Block → Option Nat
  | .leaf _ => some 0
  | .fork (.leaf _) _ => none
  | .fork (.fork a b) r =>
    if wt (.fork a b)=m then (scan m r).map Nat.succ else none

def height : Block → Nat
  | .leaf _ => 0
  | .fork s r => (scan (wt s) (.fork s r)).getD 0

theorem scanChain (c : Chain m h q) : scan m q = some h := by
  induction c with
  | nil => rfl
  | cons e _ ih => rw [scan,if_pos e,ih];rfl

theorem parse (u : scan m q = some h) : Chain m h q := by
  induction q generalizing h with
  | leaf i =>
    rw [scan,Option.some.injEq] at u
    subst h
    match i with | none => exact .nil
  | fork a b _ ih =>
    cases a with
    | leaf => rw [scan] at u;contradiction
    | fork p q =>
      rw [scan] at u
      split at u
      · rename_i e
        cases j : scan m b with
        | none => rw [j] at u;contradiction
        | some n =>
          rw [j,Option.map_some,Option.some.injEq] at u
          subst h
          exact .cons e (ih j)
      contradiction

theorem heightChain (c : Chain m h q) : height q=h := by
  have j := scanChain c
  cases c with
  | nil => rfl
  | cons e _ => rw [height,e,j]; rfl

theorem positive (q : Block) (u : 0<height q) : ∃ m, Chain m (height q) q := by
  cases q with
  | leaf => contradiction
  | fork a b =>
    rw [height] at u ⊢
    cases h : scan (wt a) (.fork a b) with
    | none => rw [h] at u;contradiction
    | some n => exact ⟨_,parse h⟩

end FrontierResearch.SingleInnerChain

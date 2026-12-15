import FrontierResearch.Last1215Expression
import FrontierResearch.Last1215Exclusion

/-! The source bodies are literal proper trees. Completeness
makes the test at the actual closed K and U convertible to K. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open T Parallel Head
open HaltCost (Strict)
open SingleArbitrary1215 (toSteps rawPath dropK feed fill tw reduceTag selectFirst selectLast)
open Cancel (steps_conv)

variable {n h : Nat} {m : CL} {g a b d p q s t x y z : T n}

open SinglePayload (hits)
open SingleFollow (fst snd thd)
open SingleStack (pureX)

def promise (c : Row) : Prop := hits fst c = 1 ∧ hits snd c = 1 ∧ 2 ≤ hits thd c

theorem pureBlock (m : CL) (h : Nat) : pureX (block Body.fork hole m h) := by
  have r : Morph (@Body.fork 3) SingleArbitrary1215.unitOp (fun d _ => pureX d) :=
    ⟨fun p q => Bool.and_eq_true_iff.mpr ⟨p,q⟩⟩
  exact r.block (z := hole) (Z := ()) rfl m h

theorem older {c : Row} (v : pureX c) : hits fst c = 0 ∧ hits snd c = 0 := by
  induction c with
  | leaf i =>
    cases i with
    | none => exact ⟨rfl,rfl⟩
    | some => contradiction
  | fork _ _ i j =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨p,q⟩ := i a
    obtain ⟨w,x⟩ := j b
    rw [hits,hits,p,q,w,x]
    exact ⟨rfl,rfl⟩

theorem promised (m : CL) (h : Nat) : promise (body m h) := by
  have u := older (pureBlock m h)
  let r := block Body.fork hole m h
  change 0+ (1+0) + hits fst r + 0 = 1 ∧
    1+(0+0) + hits snd r + 0 = 1 ∧ 2 ≤ 0+(0+1) + hits thd r + 2
  rw [show hits fst r = 0 from u.1,show hits snd r = 0 from u.2]
  omega

theorem distinct (m : CL) (h : Nat) : (input m h).Nodup := by
  simp only [input,LastBlock.basis,List.nodup_cons,List.mem_singleton,List.not_mem_nil,
    List.nodup_nil,not_false_eq_true,and_true]
  intro e
  cases e

def Enough (m : CL) (h : Nat) := depth jump ≤ h ∧ depth (start m) ≤ h
def ruleTerm (m : CL) (h n : Nat) := sub (n := n) Empty.elim (Rule.term ⟨3,body m h⟩)

def Acts (m : CL) (h : Nat) (g : T n) :=
  ∀ a b z, Strict (g ⬝ a ⬝ b ⬝ z) (expand T.ap a b z m h)

theorem acts (m : CL) (h n : Nat) : Acts m h (ruleTerm m h n) := by
  intro a b z
  let σ : V 3 → T n := cons z (cons b (cons a Empty.elim))
  have e : Morph (@Body.fork 3) T.ap (fun r y => sub σ r.term = y) := by
    constructor
    intro p q r s t v
    rw [Body.term,sub,t,v]
  have eq : sub σ (body m h).term = expand T.ap a b z m h :=
    e.expand (a := kr) (b := gr) (z := hole) rfl rfl rfl m h
  rw [← eq]
  open BinaryBridge in
    exact ⟨_,.left (.left (take (m := 0) (lam (lam (body m h).term)) Empty.elim a)),
      .more (Move.left (take (m := 1) (lam (body m h).term) (cons a Empty.elim) b)).step
        (.more (take (m := 2) (body m h).term (cons b (cons a Empty.elim)) z).step (.refl _))⟩

def ClosedTest (m : CL) (h : Nat) := test T.ap k (ruleTerm m h 2) m

theorem necessary (le : Enough m h) (ok : Complete (input m h)) :
    Conv (ClosedTest m h) k := by
  obtain ⟨a,b,z,⟨v,w⟩,t⟩ :=
    necessaryRaw le.1 le.2 (pureBlock m h) ok
  have f : Morph (@Body.fork 3) T.ap
      (fun d p => Steps (SingleTrace.interp (body m h) (SingleTrace.run a b z d)) p) :=
    ⟨fun i j => i.app j⟩
  have u := f.test (k := kRow) (g := gRow) (K := k) (G := ruleTerm m h 2)
    (rawPath v) (rawPath w) m
  exact (steps_conv u).symm.trans (steps_conv (rawPath t))

theorem betaMap (n : Nat) : Morph T.ap T.ap (@Steps n) := ⟨Steps.app⟩
theorem convMap (n : Nat) : Morph T.ap T.ap (@Conv n) := ⟨Conv.ap⟩

theorem remove (xs : List (T n)) (z : T n) :
    Steps (feed (pad T.ap k xs.length z) xs) z := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (fill (dropK (pad T.ap k xs.length z) x) xs).trans ih

end FrontierResearch.Last1215

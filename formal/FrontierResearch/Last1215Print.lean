import FrontierResearch.Last1215Family

/-! SK writers on unary Scott inputs. Iterating any fixed single-hole
tree context i times is effective even when the seed also depends on i. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open SingleArbitrary1215 (series tally universal selfInput atConstant indexOf largeConstant)
open Turing (TM Runs Correct)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

open Diagonal (Eqv clI clB cl_i cl_b)
open Bracket Bracket.E
open Binary (Word write variableWord)
open SingleArbitrary1215 (AnyOnce Once copies growBy grow growLaw tallySucc)

def Prints (f : Nat → CL) := ∃ q, ∀ i, Eqv (q ⋄ tally i) (f i)

theorem fixed (a : CL) : Prints (fun _ => a) := ⟨.k ⋄ a, fun _ => .k_rule _ _⟩

theorem Prints.ap {f g : Nat → CL} (a : Prints f) (b : Prints g) :
    Prints (fun i => f i ⋄ g i) := by
  obtain ⟨u,h⟩ := a
  obtain ⟨v,j⟩ := b
  exact ⟨.s ⋄ u ⋄ v,fun i => (Eqv.s_rule _ _ _).trans (.ap (h i) (j i))⟩

def word (p : Bool → CL) (f : Nat → Word) := Prints (fun i => write p (f i))
def tree (p : Bool → CL) (f : Nat → Row) :=
  word p (fun i => Binary.body variableWord (f i))

variable {p : Bool → CL} {f g : Nat → Row} {D : Row → Row}

theorem cat {u v : Nat → Word} (a : word p u) (b : word p v) :
    word p (fun i => .cat (u i) (v i)) := ((fixed clB).ap a).ap b

theorem join {u v : Nat → Word} (a : word p u) (b : word p v) :
    word p (fun i => Binary.join (u i) (v i)) :=
  cat (u:=fun _ => .bit true) (fixed (p true)) (cat a b)

theorem constTree (a : Row) : tree p (fun _ => a) := fixed _

theorem forkTree (a : tree p f) (b : tree p g) : tree p (fun i => .fork (f i) (g i)) :=
  join (u := fun i => Binary.body variableWord (f i))
    (v := fun i => Binary.body variableWord (g i)) a b

def out (p : Bool → CL) (x : Row) := write p (Binary.body variableWord x)

theorem oneContext (p : Bool → CL) (d : AnyOnce D) :
    ∃ t, ∀ a, Eqv (t ⋄ out p a) (out p (D a)) := by
  induction d with
  | hole => exact ⟨clI,fun _ => cl_i _⟩
  | @left f b _ _ ih =>
    obtain ⟨u,h⟩ := ih
    let e : E 1 := Binary.pairExpr p (lit u ⊚ v 0) (lit (out p b))
    refine ⟨fn1 e,fun a => (beta1 e (out p a)).trans ?_⟩
    exact .ap (.refl _) (.ap (.ap (.refl clB) (h a)) (.refl (out p b)))
  | @right f a _ _ ih =>
    obtain ⟨u,h⟩ := ih
    let e : E 1 := Binary.pairExpr p (lit (out p a)) (lit u ⊚ v 0)
    refine ⟨fn1 e,fun b => (beta1 e (out p b)).trans ?_⟩
    exact .ap (.refl _) (.ap (.refl (clB ⋄ out p a)) (h b))

def composer (u : CL) := growBy (clB ⋄ u) clI

theorem iterated {u : CL} (w : ∀ x, Eqv (u ⋄ out p x) (out p (D x)))
    (i : Nat) (x : Row) :
    Eqv (composer u ⋄ tally i ⋄ out p x) (out p (copies D x i)) := by
  induction i with
  | zero =>
    have t : Eqv (composer u ⋄ tally 0) clI :=
      (growLaw _ _ _).trans (.k_rule _ _)
    exact (t.app_right _).trans (cl_i _)
  | succ i ih =>
    let q := clB ⋄ u
    have a : Eqv (fn2 (grow q) ⋄ composer u ⋄ tally i)
        (q ⋄ (composer u ⋄ tally i)) := beta2 (grow q) _ _
    have t := ((growLaw q clI (tally (i+1))).trans (tallySucc i _ _)).trans a
    exact ((t.app_right _).trans (cl_b _ _ _)).trans ((Eqv.ap (.refl u) ih).trans (w _))

theorem iterTree (d : AnyOnce D) (a : tree p f) :
    tree p (fun i => copies D (f i) i) := by
  obtain ⟨u,hu⟩ := oneContext p d
  have e : Prints (fun i => composer u ⋄ tally i) := ⟨composer u,fun _ => .refl _⟩
  obtain ⟨t,w⟩ := e.ap a
  exact ⟨t,fun i => (w i).trans (iterated hu i (f i))⟩

theorem liftTree (d : AnyOnce D) (a : tree p f) : tree p (fun i => D (f i)) := by
  obtain ⟨u,hu⟩ := oneContext p d
  obtain ⟨t,w⟩ := (fixed u).ap a
  exact ⟨t,fun i => (w i).trans (hu _ )⟩

end FrontierResearch.Last1215

import FrontierResearch.SinglePairing

/-! A last D with an L immediately on each side. No conditions on earlier letters or the length of the final L-run. -/
namespace FrontierResearch.SingleSolitary
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleValid SingleWord SinglePairing
open SingleStation (Network)
open SingleLastD (Twin)
open SingleYield (ap lift)
open SingleHead (Hit Later)
open LastBlock (basis)

inductive Ending : Word → Prop
  | first : Ending (.L (.D .start))
  | later : Ending (.L (.D (.L w)))
  | more : Ending w → Ending (.L w)

theorem endL (e : Ending w) (a z : Raw) : ∃ y, form a z w = a ⋄ y := by
  cases e <;> exact ⟨_,rfl⟩

theorem regular (v : Valid c a) (n : ¬ Path c a F) (i : Valid c z)
    (h : Avoids c a) (w : Word) : Valid c (form a z w) := by
  induction w with
  | start => exact .ap v i (fun _ => h)
  | L _ ih => exact .ap v ih (fun _ => h)
  | D _ ih => exact SingleValid.apply ih v n

theorem bigger (h : Path c a X) (z : Raw) (w : Word) :
    Valid c (form a z (.D w)) ∧ ¬ Path c (form a z (.D w)) F := by
  obtain ⟨l,b,e⟩ := center w a z
  cases l with
  | nil => contradiction
  | cons x l =>
    change Valid c (form a z w ⋄ a) ∧ ¬ Path c (form a z w ⋄ a) F
    rw [e]
    have g := ap (lift h (x :: l)) a
    have u : ∃ y v, stack X (x :: l) = y ⋄ v ∧ startsX y := by
      have f (p : Raw) (o : startsX p) (v : Raw) (l : List Raw) :
          ∃ y t, stack (p ⋄ v) l = y ⋄ t ∧ startsX y := by
        induction l generalizing p v with
        | nil => exact ⟨_,_,rfl,o⟩
        | cons b _ ih => exact ih (p ⋄ v) o b
      exact f X rfl x l
    obtain ⟨y,t,d,r⟩ := u
    rw [d] at g
    refine ⟨.big ⟨_,_,_,g,r⟩,fun p => ?_⟩
    cases converge g r p with | more f _ => cases f

theorem Xnext (v : Valid c a) (h : Path c a X) (i : Valid c p ∧ ¬ Path c p F) :
    Valid c (a ⋄ p) ∧ ¬ Path c (a ⋄ p) F := by
  refine ⟨SingleValid.apply v i.1 i.2,fun e => ?_⟩
  cases converge (ap h p) rfl e with | more f _ => cases f

theorem atX (v : Valid c a) (h : Path c a X) (z : Raw) (e : Ending w) :
    Valid c (form a z w) ∧ ¬ Path c (form a z w) F := by
  induction e with
  | first | later => exact Xnext v h (bigger h z _)
  | more _ ih => exact Xnext v h ih

def Pending (c : Row) (a p : Raw) := Valid c p ∨ ∃ v i,
  p = form a v (SingleHot.power i) ∧ Path c v F

theorem left (v : Valid c a) (i : Pending c a p) : ¬¬ Pending c a (a ⋄ p) := by
  intro no
  rcases i with t | ⟨z,j,rfl,e⟩
  · exact no (.inl (SingleValid.apply v t (fun h => no (.inr ⟨p,0,rfl,h⟩))))
  exact no (.inr ⟨z,j+1,rfl,e⟩)

theorem right (s : Network) (b : Twin s) (v : Valid s.c a) (h : Path s.c a .u)
    (i : Pending s.c a p) : Valid s.c (p ⋄ a) := by
  rcases i with t | ⟨z,j,rfl,e⟩
  · exact SingleValid.apply t v (notF h .u)
  obtain ⟨l,_,q⟩ := (SingleLastD.both s b h z (SingleHot.power j)).2 [X,X] (by decide)
  exact .late ⟨2,back q (stack_hit ⟨_,e,rfl⟩ l)⟩

theorem pending (s : Network) (b : Twin s) (v : Valid s.c a) (h : Path s.c a .u)
    (i : Valid s.c z) (w : Word) : ¬¬ Pending s.c a (form a z w) := by
  induction w with
  | start => exact left v (.inl i)
  | L _ ih => exact fun no => ih (fun t => left v t no)
  | D _ ih => exact fun no => ih (fun t => no (.inl (right s b v h t)))

theorem Unext (v : Valid c a) (h : Path c a .u) (i : Valid c p ∧ ¬ Path c p F) :
    Valid c (a ⋄ p) ∧ ¬ Path c (a ⋄ p) F :=
  ⟨SingleValid.apply v i.1 i.2,notF (ap h p) .u1⟩

theorem atU (s : Network) (b : Twin s) (v : Valid s.c a) (h : Path s.c a .u)
    (i : Valid s.c z) (e : Ending w) :
    ¬¬ (Valid s.c (form a z w) ∧ ¬ Path s.c (form a z w) F) := by
  intro no
  induction e with
  | first =>
    exact pending s b v h i .start (fun t =>
      no (Unext v h ⟨right s b v h t,notF (ap (ap h _) _) .u2⟩))
  | @later w =>
    exact pending s b v h i (.L w) (fun t =>
      no (Unext v h ⟨right s b v h t,notF (ap (ap h _) _) .u2⟩))
  | more _ ih => exact ih (fun t => no (Unext v h t))

theorem keeps (m r : Nat) (e : Ending w) : Preserves (net (copies (m+2)) w (copies r)) := by
  apply ok _ _ _ (endL e)
  intro a z v n i no
  apply no
  apply regular v n i
  refine ⟨fun h => no (atX v h z e).1,fun h => ?_⟩
  let s := net (copies (m+2)) w (copies r)
  have t : Twin s := fun p => ⟨fill p (copies m),rfl⟩
  exact atU s t v h i e (fun u => no u.1)

theorem denied (m r : Nat) (e : Ending w) :
    ¬ Represents (basis (rule (copies (m+2)) w (copies r))) SingleReturn.turn ∧
    ¬ SingleOpen.Composition (rule (copies (m+2)) w (copies r)) :=
  ⟨closed _ (keeps m r e),composition _ (keeps m r e)⟩

theorem excluded (m r : Nat) (e : Ending w) :
    ¬ Complete (basis (rule (copies (m+2)) w (copies r))) :=
  fun h => (denied m r e).1 (h _)

end FrontierResearch.SingleSolitary

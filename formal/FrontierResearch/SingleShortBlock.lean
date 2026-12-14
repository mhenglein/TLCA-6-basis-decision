import FrontierResearch.SingleShortHold

/-! With zero or one leading copies, a first LD after the last DD forbids exchange. At physical m=0, r=1 even a double D ending a run of length exactly two suffices. -/
namespace FrontierResearch.SingleShortBlock
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleValid SinglePairing SingleWord SingleShortHold
open SingleShortPair (End)
open SingleSolitary (Xnext bigger Unext regular)
open SingleHot (HasD power)
open LastBlock (basis)
inductive Blocked : Nat → Nat → Word → Prop
  | first : Blocked m r (.D .start)
  | later : Blocked m r (.D (.L (.D (.D t))))
  | two : Blocked 0 0 (.D (.D .start))
  | afterL : Blocked 0 0 (.D (.D (.L t)))
  | left : Blocked m r t → Blocked m r (.L t)
  | pair : Blocked m r t → Blocked m r (.D (.L t))

variable {m r : Nat} {w t : Word} {a z : Raw}

theorem occurs (b : Blocked m r t) : HasD t := by
  induction b with
  | left _ ih =>
    intro i
    cases i with
    | zero => intro e;cases e
    | succ i => exact fun e => ih i (Word.L.inj e)
  | _ => intro i; cases i <;> intro e <;> cases e

theorem atU (s : Setup m r w a) (v : Valid (row m r w) z)
    (b : Blocked m r t) : ¬¬ Safe (row m r w) (form a z t) := by
  induction b with
  | first => exact ld s v
  | @later _ _ t =>
    exact fun no => restore s v t (fun h => ld s h no)
  | two => exact fun no => restore s v .start (fun h => no ⟨h,low s _⟩)
  | @afterL t => exact fun no => restore s v (.L t) (fun h => no ⟨h,low s _⟩)
  | left _ ih => exact fun no => ih s v (fun h => no (Unext s.valid s.path h))
  | pair _ ih => exact fun no => ih s v (fun h => ld s h.1 no)

theorem atX (v : Valid c a) (h : Path c a X) (b : Blocked m r t) (z : Raw) :
    Safe c (form a z t) := by
  induction b with
  | left _ ih => exact Xnext v h ih
  | _ => exact bigger h z _

theorem keeps (j : m ≤ 1) (b : Blocked m r w) (e : End w) :
    Preserves (net (copies m) w (copies r)) := by
  apply SingleShortPair.ok _ _ e
  intro a z v n h no
  apply no
  apply regular v n h
  exact ⟨fun f => no (atX v f b z).1,
    fun f => atU ⟨j,occurs b,v,f⟩ h b (fun q => no q.1)⟩

theorem denied (j : m ≤ 1) (b : Blocked m r w) (e : End w) :
    ¬ Represents (basis (row m r w)) SingleReturn.turn ∧
    ¬ SingleOpen.Composition (row m r w) :=
  ⟨closed _ (keeps j b e),composition _ (keeps j b e)⟩

theorem exchange (j : m ≤ 1) (b : Blocked m r w) :
    ¬ Represents (basis (row m r w)) SingleReturn.turn := by
  cases w with
  | start => exact (occurs b 0 rfl).elim
  | L => exact (denied j b .left).1
  | D w =>
    cases w with
    | start => exact (denied j b .first).1
    | L => exact (denied j b .later).1
    | D => exact SingleEnding.refuses m (copies r) .dd

theorem excluded (j : m ≤ 1) (b : Blocked m r w) :
    ¬ Complete (basis (row m r w)) :=
  fun h => exchange j b (h _)

def doubleEnd : Word → Bool
  | .D (.D _) => true
  | _ => false

def test (m r : Nat) : Word → Bool
  | .start => false
  | .L u => test m r u
  | .D .start => true
  | .D (.L u) => doubleEnd u || test m r u
  | .D (.D (.D _)) => false
  | .D (.D _) => m == 0 && r == 0

theorem check (b : Blocked m r w) : test m r w := by
  induction b with
  | first | later | two | afterL => rfl
  | left _ ih => exact ih
  | pair _ ih => rw [test,ih,Bool.or_true]

theorem reflect (m r : Nat) (w : Word) : test m r w → Blocked m r w := by
  match w with
  | .start => intro g;contradiction
  | .L w => exact fun g => .left (reflect m r w g)
  | .D .start => exact fun _ => .first
  | .D (.L w) =>
    rw [test,Bool.or_eq_true]
    rintro (h|h)
    · cases w with
      | D u => cases u <;> first | contradiction | exact .later
      | _ => contradiction
    · exact .pair (reflect m r w h)
  | .D (.D .start) =>
    rw [test,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
    rintro ⟨rfl,rfl⟩
    exact .two
    · intro u e;cases e
  | .D (.D (.L _)) =>
    rw [test,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
    rintro ⟨rfl,rfl⟩
    exact .afterL
    · intro u e;cases e
  | .D (.D (.D _)) => intro g;contradiction

theorem reject (j : m ≤ 1) (h : test m r w) :
    ¬ Complete (basis (row m r w)) := excluded j (reflect _ _ _ h)

end FrontierResearch.SingleShortBlock

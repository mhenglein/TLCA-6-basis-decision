import FrontierResearch.SingleTwinSim

/-! Separate the leading list from the two final inputs. -/
namespace FrontierResearch.SingleTwinForm
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (last basis feed)
open SingleShape (Block dot)
open SingleShadowSquare (square node)
open SingleShadowRho (rho)
open SingleYield (ap lift)
open SingleTwinSim
variable {c d : Row} {a b t z p q x y W f p' q' a' b' t' z' : Raw}
variable {e r s l : List Raw} {i j k n m h N : Nat}
variable {P Q : List Block} {w : Block}

def front (P : List Block) := feed gr P

def rule (P : List Block) : Row := .fork (.fork (front P) (.fork kr hole)) hole

abbrev B (P : List Block) (b z : Raw) := run .k b z (front P)

theorem feedRun (d : Row) (P : List Block) (a b t : Raw) :
    ∃ l, l.length=P.length ∧ run a b t (feed d P) = stack (run a b t d) l := by
  induction P generalizing d with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p s ih =>
    obtain ⟨l,z,g⟩ := ih (.fork d (last p))
    exact ⟨run a b t (last p)::l,congrArg Nat.succ z,g⟩

theorem fix (a b t : Raw) (P : List Block) : run a b t (front P) = B P b t := by
  have aux (d : Row) (h : run a b t d = run .k b t d) :
      run a b t (feed d P) = run .k b t (feed d P) := by
    induction P generalizing d with
    | nil => exact h
    | cons p s ih =>
      apply ih (.fork d (last p))
      rw [run,run,h,SingleOrbitBase.read,SingleOrbitBase.read]
  exact aux gr rfl

theorem fire {a b t : Raw} : Step (rule P) (.u ⋄ a ⋄ b ⋄ t)
    (B P b t ⋄ (a ⋄ t) ⋄ t) := by
  have s := Step.u (c:=rule P) (a:=a) (b:=b) (z:=t)
  change Step _ _ (run a b t (front P) ⋄ (a ⋄ t) ⋄ t) at s
  rw [fix] at s
  exact s

theorem first (v : Pass (rule P) (B P b z) (t ⋄ z) (z::e) r n) :
    Pass (rule P) .u t (b::z::e) (z::r) (n+1) := by
  rw [← fix t b z P] at v
  exact .u (.left (.right v (.left .here)))

theorem finalName {v : V 3} (s : Walk c a b t (last w) v e r n) : v=thd := by
  induction w generalizing e n with
  | leaf => cases s;rfl
  | fork x y ih jh =>
    rw [last] at s
    cases s with
    | left g => exact ih g
    | right _ g => exact jh g

theorem oldSide {v : V 3} (s : Walk c a b t (feed d P) v e r n) (k : v≠thd) :
    ∃ l, l.length=P.length ∧ Walk c a b t d v (l++e) r n := by
  induction P generalizing d with
  | nil => exact ⟨[],rfl,s⟩
  | cons p s' ih =>
    obtain ⟨l,h,u⟩ := ih (d:=.fork d (last p)) s
    cases u with
    | right _ g => exact (k (finalName g)).elim
    | left g => exact ⟨_::l,congrArg Nat.succ h,g⟩

end FrontierResearch.SingleTwinForm

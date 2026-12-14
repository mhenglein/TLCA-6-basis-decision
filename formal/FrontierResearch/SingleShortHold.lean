import FrontierResearch.SingleShortPair

/-! Cancel an entire outstanding word at DD. At the single block LD, just the current input matters. -/
namespace FrontierResearch.SingleShortHold
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleValid SinglePairing SingleWord
open SingleYield (ap)
open SingleHot (HasD Strong)
open SingleShape (dot)
variable {m r : Nat} {w : Word} {a p z : Raw}

def row (m r : Nat) (w : Word) := rule (copies m) w (copies r)
local notation "C" => row m r w

structure Setup (m r : Nat) (w : Word) (a : Raw) : Prop where
  short : m ≤ 1
  hasD : HasD w
  valid : Valid (row m r w) a
  path : Path (row m r w) a .u

theorem double (s : Setup m r w a) (z : Raw) (d : Word) :
    Strong C z (form a z d ⋄ a ⋄ a) := by
  match m with
  | 0 => exact (SingleHeat.holds (w := w) (ts := copies r) s.path s.hasD z d).2.2
  | 1 => exact (SingleSeed.holds (w := w) (ts := copies r) s.path s.hasD z d).2.2
  | _+2 => have := s.short;exfalso;omega

theorem single (s : Setup m r w a) (b : Strong C z p) :
    Strong C z (a ⋄ p ⋄ a) := by
  match m with
  | 0 => exact SingleWordTest.suffixZero (w := w) (ts := copies r) s.path b
  | 1 => exact SingleWordTest.suffixOne (w := w) (ts := copies r) s.path b
  | _+2 => have := s.short;exfalso;omega

theorem delay (f : Path c z F) (b : Strong c z p) : Valid c p := by
  obtain ⟨l,_,h⟩ := b X X
  exact .late ⟨2,back h (stack_hit ⟨_,f,rfl⟩ l)⟩

def Opened (c : Row) (a p : Raw) := Valid c p ∨
  ∃ z d, p = form a z d ∧ Path c z F

theorem pending (s : Setup m r w a) (h : Valid C z) (d : Word) :
    ¬¬ Opened C a (form a z d) := by
  induction d with
  | start =>
    intro no
    exact no (.inl (SingleValid.apply s.valid h (fun e => no (.inr ⟨z,.start,rfl,e⟩))))
  | L d ih =>
    intro no
    apply ih
    rintro (b | ⟨y,t,e,f⟩)
    · exact no (.inl (SingleValid.apply s.valid b (fun q => no (.inr ⟨_,.start,rfl,q⟩))))
    · exact no (.inr ⟨y,.L t,congrArg (Raw.ap a) e,f⟩)
  | D d ih =>
    intro no
    apply ih
    rintro (b | ⟨y,t,e,f⟩)
    · exact no (.inl (SingleValid.apply b s.valid (notF s.path .u)))
    · exact no (.inr ⟨y,.D t,congrArg (fun x => x ⋄ a) e,f⟩)

theorem restore (s : Setup m r w a) (h : Valid C z) (d : Word) :
    ¬¬ Valid C (form a z d ⋄ a ⋄ a) := by
  intro no
  apply pending s h d
  rintro (b | ⟨y,t,e,f⟩)
  · have n := notF s.path .u
    exact no (SingleValid.apply (SingleValid.apply b s.valid n) s.valid n)
  · rw [e] at no
    exact no (delay f (double s _ _))

def Safe (c : Row) (p : Raw) := Valid c p ∧ ¬ Path c p F

theorem ld (s : Setup m r w a) (h : Valid C p) : ¬¬ Safe C (a ⋄ p ⋄ a) := by
  intro no
  have n := notF (ap (ap s.path p) a) .u2
  have e : ¬ Path C p F := fun f =>
    no ⟨delay f (single s (SingleHot.init _ _)),n⟩
  exact no ⟨SingleValid.apply (SingleValid.apply s.valid h e) s.valid (notF s.path .u),n⟩

theorem low (s : Setup 0 0 w a) (p : Raw) :
    ¬ Path (row 0 0 w) (a ⋄ p ⋄ a ⋄ a) F := by
  have h := SingleHeat.call (w := w) (ts := []) s.path p a a
  exact notF (SingleArity.trans h (ap (ap s.path _) _)) .u2

end FrontierResearch.SingleShortHold

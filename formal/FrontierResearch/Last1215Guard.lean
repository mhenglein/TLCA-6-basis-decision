import FrontierResearch.Last1215Layers

/-! The inner program can be arbitrarily large. The two equal
padding lengths protect every occurrence inside the program and
the switch. Entry by any final square has a rigid equality case. -/
namespace FrontierResearch.Last1215
open SingleTrace SingleFollow SingleFollowHead SingleTimeBase
open SingleArity (trans)
open SingleYield (ap)
open TriadRows (Row kr gr hole)

variable {c d f : Row} {a b z p q t x : Raw} {e r s : List Raw} {N n m : Nat}

variable {i : Int} {h : Nat} {j : Row}

def Rejects (c d : Row) :=
  ∀ a b z, Ready c a b z → ¬Path c (run a b z d) .k

theorem repeatScore (ih : IH c N) (l : depth d ≤ h)
    (s : Score c N a b z f i) (g : (h : Int) ≤ i) (n : Nat) :
    Score c N a b z (pad Body.fork d n f) (i+n) := by
  induction n with
  | zero => simp only [Int.natCast_zero,Int.add_zero]; exact s
  | succ n u => exact Score.raise (fork ih (byDepth ih d) u) (by omega)

theorem noProfit (ih : IH c N) (l : depth d ≤ h)
    (s : Score c N a b z f i) (g : (h : Int) ≤ i)
    (v : ¬Path c (run a b z d) .k) (n : Nat) :
    Score c N a b z (pad Body.fork d n f) i := by
  induction n with
  | zero => exact s
  | succ n u => exact Score.raise (held ih v (byDepth ih d) u) (by omega)

theorem five (ih : IH c N) (l : depth d ≤ h) (fail : Rejects c d) :
    Score c N a b z (pad Body.fork d 5 (pad Body.fork kRow h (sequence 5))) (30+h) := by
  intro e r n m w act lt
  by_cases ready : Ready c a b z
  · have s₅ : Score c N a b z (sequence 5) 30 := goodSeq ih ready 5
    exact noProfit ih l (padScore ih h s₅ (by decide)) (by omega) (fail a b z ready) 5 w act lt
  have s₅ : Score c N a b z (sequence 5) 25 := badSeq ih ready 5
  have test := repeatScore ih l (padScore ih h s₅ (by decide)) (by omega) 5 w act lt
  omega

theorem coreBound (ih : IH c N) (switch : depth j ≤ h) (l : depth d ≤ h)
    (fail : Rejects c d) :
    Score c N a b z (protect j d h) (31+h) := by
  intro e r n m w a lt
  have := fork ih (byDepth ih j) (five ih l fail) w a lt
  omega

theorem tails (ih : IH c N) (l : Score c N a b z d (i+n)) (h : 0 ≤ i) :
    Score c N a b z (trail Body.fork kRow n d) i := by
  induction n generalizing i with
  | zero => rw [Int.natCast_zero,Int.add_zero] at l; exact l
  | succ n u =>
    have v : Score c N a b z (trail Body.fork kRow n d) (i+1) :=
      u (Score.raise l (by omega)) (by omega)
    intro e r n m w act lt
    have := fork ih v (square ih) w act lt
    omega

def Safe (c d : Row) :=
  ∀ {N a b z e r n m}, IH c N → Walk c a b z d thd e r n → On c z r m → n < N →
    e.length ≤ r.length ∧ (e.length = r.length → Path c (run a b z d) (.k ⋄ (z ⋄ z)))

theorem safe (switch : depth j ≤ h) (l : depth d ≤ h) (fail : Rejects c d) :
    Safe c (gated j d h) := by
  intro N a b z e r n m ih w act lt
  let v := trail Body.fork kRow (h+31) (protect j d h)
  have h₀ : Score c N a b z (protect j d h) (↑(h+31 : Nat)) := by
    intro e r n m w a' lt
    have := coreBound ih switch l fail w a' lt
    omega
  have q : Score c N a b z v 0 := tails ih (Score.raise h₀ (by omega)) (by decide)
  change Walk c a b z (.fork v (.fork hole hole)) thd e r n at w
  cases w with
  | left w =>
    have := q w act lt
    rw [List.length_cons] at this
    exact ⟨by omega,by intro e; omega⟩
  | right p w =>
    have len := square ih w act (by omega)
    obtain ⟨le,kp,_⟩ := ih p (along w act) (by omega)
    exact ⟨by omega,fun eq => ap (kp (by omega)) _⟩

end FrontierResearch.Last1215

import FrontierResearch.SingleZeroList

/-! The index of a padded selector stays clear of both distant startup positions. In the narrow startup the fourth slot is reserved for the second selection. -/
namespace FrontierResearch.SingleZeroEntries
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleBlankBase (Layers rank low)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
variable {v : Layers}
open SingleZeroSelector (bound)
open SingleZeroFrame (Frame I pos)
variable {b : Frame s}
open SingleZeroList (Table entry atK ordinary regular special restore extra)

theorem high (b : Frame s) :
    bound s b.d.v+6 < I b ∧ bound s b.d.v+6 < pos b ∧ I b < b.a ∧ pos b < b.a+2 := by
  have := b.high
  have := b.d.r
  unfold I pos
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem low (h : Table b l) (p : 1 ≤ i) (q : i ≤ bound s b.d.v+3)
    (f : i=3 → b.n=2 → False) : Hit l i (regular b i) := by
  have := high b
  have v := h i (by omega)
  rw [entry,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (fun u => f u.1 u.2),if_neg (fun u => by have := u.1;omega)] at v
  exact v

theorem second (h : Table b l) : Hit l 1 (regular b 1) :=
  low h (by decide) (by omega) (fun u => by contradiction)

theorem atSelector (h : Table b l) (p : s.r+rank s+1 ≤ i)
    (q : i ≤ bound s b.d.v+3) : Hit l i (regular b i) := by
  apply low h (by omega) q
  intro e f
  rcases b.mode with m|⟨r,g,_⟩
  · omega
  unfold R at r
  omega

theorem atEnd (h : Table b l) : Hit l (b.a+2) (atK b) := by
  have g := h (b.a+2) (by omega)
  rw [entry,if_neg (by omega),if_pos rfl] at g
  exact g

theorem atI (h : Table b l) : Hit l (I b) (if b.n=2 then special b else ordinary b) := by
  have := high b
  have g := h (I b) (by omega)
  rw [entry,if_neg (by omega),if_neg (by omega),if_pos rfl] at g
  exact g

theorem fourth (h : Table b l) (n : b.n=2) : Hit l 3 (restore b) := by
  have := high b
  have g := h 3 (by omega)
  rw [entry,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos ⟨rfl,n⟩] at g
  exact g

theorem atPos (h : Table b l) (n : 2<b.n) : Hit l (pos b) (extra b) := by
  have := high b
  have r : R s=2 := by rcases b.mode with m|⟨r,_⟩;omega;exact r
  have a : pos b < I b := by unfold pos I at *;omega
  have g := h (pos b) (by omega)
  rw [entry,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (fun u => by have := u.1;omega),if_pos ⟨rfl,n⟩] at g
  exact g

end FrontierResearch.SingleZeroEntries

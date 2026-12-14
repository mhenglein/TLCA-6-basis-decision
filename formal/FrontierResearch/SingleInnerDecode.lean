import FrontierResearch.SingleInnerSave

/-! The decoder selects the penultimate slot. A mixed block supplies the independent parity check. -/
namespace FrontierResearch.SingleInnerDecode
open T SingleWire SingleLength SingleList SingleInnerBase
open SingleShape (Block)
open SingleSeries (pad old_pad)
open SingleGrade (extra push)
open LastBlock (basis)
variable {l f g : List Block} {q : Block} {x y a b p : T 1} {i j d : Nat}
open SingleInnerSave
open SinglePath (aligned)
open LastBlock (last feed)
open TriadRows (Row)

def Mixed (q : Block) := ∀ i, aligned i (last q) = false

theorem carry {p : Row} (h : ∀ i, aligned i p = false) (l : List Block) :
    ∀ i, aligned i (feed p l) = false := by
  induction l generalizing p with
  | nil => exact h
  | cons q l ih =>
    apply ih
    intro i
    rw [aligned,h,Bool.false_and]

theorem witness (f g : List Block) (h : Mixed q) :
    aligned false (rule (f++q::g)) = false := by
  rw [shape,SingleShape.feed_append,feed]
  have m : ∀ i, aligned i (.fork (feed TriadRows.kr f) (last q)) = false := by
    intro i
    rw [aligned,h,Bool.and_false]
  simp only [aligned,carry m,Bool.false_and,Bool.and_false]

def readAt (l : List Block) (p : T 1) (j : Nat) :=
  W l p (w l (pad (j+1) k))

theorem extract (h : Puts a j) (l : List Block) (y : T 1) :
    Conv (box l a y ⬝ pad j k) (inner l y (pad j k)) := by
  obtain ⟨_,u,v⟩ := h (pad j k) (inner l y (pad j k))
  have e := v.trans (push (SingleTail.finish u) _)
  exact (openBox l _ _ _).trans ((push e _).trans (k_two _ _))

theorem depth (v : Holds l a (l.length+2+i) p) (h : Puts a j) :
    SingleGrade.D (form l) i := by
  refine ⟨readAt l p j,known v.1 (oldw (old_pad _ (old_k _))),fun x => ?_⟩
  let z : T 1 := pad j k
  let y := pad (l.length+2+i) x
  have u := (fire l p (w l (pad (j+1) k)) x).trans
    ((fire l _ _ _).trans (push (.ap (v.2 x) (k_two _ _)) _))
  apply u.trans
  apply (push (extract h _ _) x).trans
  have e := extra (extra (count y (slots l z)) z) x
  rw [sizeSlots] at e
  exact remove (l.length+2) i e

theorem high (h : Puts a j) (v : Return l a b d) : SingleGrade.High (form l) := by
  obtain ⟨i,p,e,g⟩ := many v (l.length+2+2)
  obtain ⟨t,rfl⟩ : ∃ t, i=l.length+2+t := ⟨i-(l.length+2),by omega⟩
  exact ⟨t,Nat.le_of_add_le_add_left e,depth g h⟩

theorem complete (v : Stored (f++q::g) q i) (t : g.length+2 ≤ i) (m : Mixed q) :
    Complete (basis (rule (f++q::g))) := by
  obtain ⟨d,rfl⟩ : ∃ d, i=g.length+(d+2) := ⟨i-(g.length+2),by omega⟩
  obtain ⟨_,_,_,h,s⟩ := useSlot v
  exact SingleThreshold.finish (.inl rfl) (high h s) (witness f g m)

end FrontierResearch.SingleInnerDecode

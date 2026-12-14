import FrontierResearch.SingleTail

/-! With a long enough projection, the padded calls give composition.
Use it to add K wrappers to a rightmost slot without assuming identity. -/
namespace FrontierResearch.SingleRoute
open T SingleShape SingleWire SingleLength SingleTail
open SingleSeries (pad old_pad)
open SingleDepth (Has)

def amount (d : Form) := d.rest.length+1 + (d.rest.length+1)

def h (d : Form) (p a b : T n) := call d b (call d a p)

theorem after {p : T n} (wp : Wraps p (amount d)) (a b x : T n) :
    Conv (h d p a b ⬝ x) (a ⬝ (b ⬝ x)) :=
  finish (shift (wp _) (merge (all d a p (b ⬝ x)) (all d b (call d a p) x)))

theorem body_slot {b : T (n+1)} (hb : Old (row d) b) : Context (row d) (call d b) := by
  unfold call pair
  cases e : d.swap
  · exact .right (old_pad _ hb) (.left (old_u _) (SingleSeries.pad_context _ _))
  · exact .left (old_ap (old_u _) (old_pad _ hb)) (SingleSeries.pad_context _ _)

theorem linear {p b : T (n+1)} (hp : Old (row d) p) (hb : Old (row d) b) :
    Context (row d) (fun a => h d p a b) :=
  SingleWire.nest (body_slot hb) (SingleTail.linear hp)

theorem right {p a : T (n+1)} (hp : Old (row d) p) (ha : Old (row d) a) :
    Context (row d) (h d p a) := SingleTail.linear (old_call ha hp)

theorem old_h {p a b : T (n+1)} (hp : Old (row d) p) (ha : Old (row d) a)
    (hb : Old (row d) b) : Old (row d) (h d p a b) := old_call hb (old_call ha hp)

def into (d : Form) (p a : T n) : Nat → T n
  | 0 => a
  | j+1 => h d p (into d p a j) k

theorem old_into {p a : T (n+1)} (hp : Old (row d) p) (ha : Old (row d) a) (j : Nat) :
    Old (row d) (into d p a j) := by
  induction j with
  | zero => exact ha
  | succ _ ih => exact old_h hp ih (old_k _)

theorem feed_into {p : T n} (wp : Wraps p (amount d)) (a x : T n) (j : Nat) :
    Conv (into d p a j ⬝ x) (a ⬝ pad j x) := by
  induction j generalizing x with
  | zero => exact .refl _
  | succ j ih =>
    have e := (after wp (into d p a j) k x).trans (ih _)
    exact e.trans (.ap (.refl _) (show Conv (pad j (k ⬝ x)) (pad (j+1) x) by
      rw [pad_add j 1]; exact .refl _))

def Flip (d : Form) (n : Nat) :=
  ∃ f : T (n+1) → T (n+1), (∀ {a}, Old (row d) a → Old (row d) (f a)) ∧
    ∀ a x, Conv (f a ⬝ x) (x ⬝ a)

theorem tools {p : T (n+1)} (hp : Old (row d) p) (wp : Wraps p (amount d))
    (ex : Flip d n) : Nonempty (Tools (row d) n) := by
  obtain ⟨l,hl,act⟩ := ex
  refine ⟨⟨h d p (l k) k,l,h d p,old_h hp (hl (old_k _)) (old_k _),hl,linear hp,
    fun a b => ready b (old_call a hp),?_,act,after wp⟩⟩
  intro x
  exact (after wp (l k) k x).trans ((act _ _).trans (k_two _ _))

end FrontierResearch.SingleRoute

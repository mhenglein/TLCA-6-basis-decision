import FrontierResearch.SingleAppend

/-! From exchange and identity to composition. Strip a leading U from
the argument of a context. Intermediate actions always have explicit
operands, so no extensionality rule is needed. -/
namespace FrontierResearch.SinglePeel
open T SingleWire SingleSeries
open TriadRows (Row)

def Flip (L : T n → T n) := ∀ a x, Conv (L a ⬝ x) (x ⬝ a)

def Peel (n m j d : Nat) :=
  ∃ G : T (n+1) → T (n+1), Context (rule m j) G ∧
    (∀ {a}, Old (rule m j) a → Exposes (rule m j) (G a)) ∧
    ∀ a x, Conv (G a ⬝ x) (a ⬝ iter (u (rule m j)) x d)

def front (m : Nat) (L : T n → T n) (a : T n) := L (pad (m+1) a)

theorem linear {L : T (n+1) → T (n+1)} (l : Context c L) (m : Nat) :
    Context c (front m L) := nest (f := L) l (pad_context _ (m+1))

theorem strip {L : T n → T n} (h : Flip L) (m j : Nat) (a x y : T n) :
    Conv (front m L a ⬝ (u (rule m j) ⬝ x) ⬝ y) (a ⬝ x) :=
  (Conv.ap (h _ _) (.refl _)).trans (extract m j x a y)

theorem start {L : T (n+1) → T (n+1)}
    (l : Context (rule m (j+1)) L) (h : Flip L) : Peel n m (j+1) j := by
  have hu : Old (rule m (j+1)) (u (rule m (j+1)) : T (n+1)) := old_u _
  refine ⟨_,nest (call_context _ _ hu) (linear l m),fun {a} ha =>
    ready hu (plug (linear l m) ha),fun a x => ?_⟩
  exact (run _ _ _ _ _).trans (strip h m (j+1) a (iter (u (rule m (j+1))) x j) _)

theorem fixed {a : T n} (h : ∀ x, Conv (a ⬝ x) x) (x : T n) (j : Nat) :
    Conv (iter a x j) x := by
  induction j with
  | zero => exact .refl _
  | succ _ ih => exact (h _).trans ih

theorem shorten {L : T (n+1) → T (n+1)} (l : Context (rule m j) L) (h : Flip L)
    {i : T (n+1)} (v : Old (rule m j) i) (e : ∀ x, Conv (i ⬝ x) x)
    (w : Peel n m j (d+1)) : Peel n m j d := by
  obtain ⟨G,g,_,t⟩ := w
  refine ⟨_,nest (call_context _ _ v) (nest g (linear l m)),fun {a} ha =>
    ready v (plug g (plug (linear l m) ha)),fun a x => ?_⟩
  have p := (Conv.ap (.refl (G (front m L a))) (fixed e x j)).trans (t _ x)
  exact (run _ _ _ _ _).trans ((Conv.ap p (.refl _)).trans
    (strip h m j a (iter (u (rule m j)) x d) i))

theorem one {L : T (n+1) → T (n+1)} (l : Context (rule m (j+2)) L) (h : Flip L)
    {i : T (n+1)} (v : Old (rule m (j+2)) i) (e : ∀ x, Conv (i ⬝ x) x) :
    Peel n m (j+2) 1 := by
  suffices ∀ d r : Nat, d+r = j+1 → Peel n m (j+2) d from this 1 j (by omega)
  intro d r
  induction r generalizing d with
  | zero =>
    intro eq
    rw [show d = j+1 by omega]
    exact start l h
  | succ r ih =>
    intro eq
    exact shorten l h v e (ih (d+1) (by omega))

end FrontierResearch.SinglePeel

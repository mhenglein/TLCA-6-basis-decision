import FrontierResearch.SingleFirst

/-! Use the first trailing block twice, erasing the other trailing
operands. Recover the last variable on both branches by the same
retraction. The final composition exposes an actual lambda. -/
namespace FrontierResearch.SingleCopy
open T SingleShape SingleWire SingleLength SingleTail SingleRoute
open SingleDepth (Has supply target)
open SingleSeries (pad)
open SingleRetract (eval degrees)
open LastBlock (basis)

def allowed (d : Form) := d.swap = true ∨ d.ps ≠ []

theorem build {p : T (n+1)} (ok : allowed d) (hp : Old (row d) p) (wp : Wraps p (amount d))
    (many : ∀ i, Has (row d) n (i+1)) : Nonempty (Tools (row d) n) := by
  apply tools hp wp
  cases s : d.swap with
  | false =>
    obtain ⟨e,he,we⟩ := many d.rest.length
    exact SingleFirst.flip s hp he wp we (ok.resolve_left (by rw [s]; intro m; cases m))
  | true =>
    have t : Has (row d) n (SingleSecond.keep d) := by
      rw [show SingleSecond.keep d = (4*d.rest.length+1)+1 by unfold SingleSecond.keep; omega]
      exact many _
    obtain ⟨e,he,we⟩ := t
    exact SingleSecond.flip s hp he wp we

theorem project {e : T n} (we : Wraps e d.rest.length) (x : T n) :
    Conv (call d k (k ⬝ e) ⬝ x) (eval x d.first) :=
  finish (shift ((Conv.ap (k_two _ _) (.refl _)).trans (we _)) (run _ _ _ _))

theorem copy {p e f g : T (n+1)} (w : Tools (row d) n)
    (hp : Old (row d) p) (wp : Wraps p (amount d))
    (he : Old (row d) e) (we : Wraps e d.rest.length)
    (hf : Old (row d) f) (hg : Old (row d) g) :
    ∃ v, Old (row d) v ∧ ∀ x,
      Conv (v ⬝ x) (f ⬝ eval x d.first ⬝ (g ⬝ eval x d.first)) := by
  have c := SingleWire.nest (right hp he)
    (SingleWire.nest (SingleRoute.linear hp hg) (.left hf .hole))
  obtain ⟨b,hb,ab⟩ := abstract_one w c
  let a := call d k (k ⬝ e)
  have ha : Old (row d) a := old_call (old_k _) (old_ap (old_k _) he)
  refine ⟨_,old_call ha hb,fun x => ?_⟩
  let y := eval x d.first
  have byx : Conv (b ⬝ (a ⬝ x)) (h d p e (h d p (f ⬝ y) g)) :=
    (Conv.ap (.refl _) (project we x)).trans (ab y)
  have z := (Conv.ap byx (.refl y)).trans ((after wp _ _ _).trans
    ((Conv.ap (.refl e) (after wp _ _ _)).trans (we _)))
  exact finish (shift z (run d a b x))

theorem complete (ok : allowed d)
    (q : Represents (basis (row d)) (target (d.rest.length+2))) :
    Complete (basis (row d)) := by
  apply RankOpen.enough (.tail _ (.head _))
  intro n a b ta tb
  have many := SingleTail.depths (supply q n)
  have long : Has (row d) n (amount d) := many _
  obtain ⟨p,hp,wp⟩ := long
  obtain ⟨w⟩ := build ok hp wp many
  have get (j : Nat) : Has (row d) n j := by
    cases j with
    | zero => exact ⟨_,w.keep,w.identity⟩
    | succ i => exact many i
  obtain ⟨e,he,we⟩ := get d.rest.length
  obtain ⟨z,hz,wz⟩ := get (degrees d.first)
  obtain ⟨v,hv,act⟩ := copy w hp wp he we
    (f := wk a) (g := wk b) ⟨_,ta,rfl⟩ ⟨_,tb,rfl⟩
  apply close_under (w.open_body hv hz)
  let x := var (n := n+1) none
  have r := unpad d.first x
  exact (w.after v z x).trans ((Conv.ap (.refl _) (wz x)).trans
    ((act _).trans (.ap (.ap (.refl _) r) (.ap (.refl _) r))))

end FrontierResearch.SingleCopy

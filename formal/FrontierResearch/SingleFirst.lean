import FrontierResearch.SingleSecond

/-! Exchange when t heads the body. Use the final outer block before
the inner child. A rightmost slot gives the map y ↦ H(E_r,y). -/
namespace FrontierResearch.SingleFirst
open T SingleShape SingleWire SingleLength SingleTail SingleRoute
open SingleSeries (pad old_pad)
open SingleRetract (degrees eval)
open LastBlock (feed)

def receive (d : Form) (p e : T n) :=
  into d p (u (row d) ⬝ pad d.ps.length (call d e p)) d.qs.length

theorem receive_old {p e : T (n+1)} (hp : Old (row d) p) (he : Old (row d) e) :
    Old (row d) (receive d p e) :=
  old_into hp (old_ap (old_u _) (old_pad _ (old_call he hp))) _

theorem receive_act {p : T n} (s : d.swap = false) (wp : Wraps p (amount d)) (e x : T n) :
    Conv (receive d p e ⬝ x) (h d p e x) := by
  change Conv _ (pair d (pad d.qs.length x) (pad d.ps.length (call d e p)))
  rw [pair,s]
  exact feed_into wp _ _ _

def part (d : Form) (p e : T n) (i : Nat) (a : T n) :=
  pair d (pad d.qs.length (k ⬝ a)) (pad i (receive d p e))

theorem part_old {p e a : T (n+1)} (hp : Old (row d) p) (he : Old (row d) e)
    (i : Nat) (ha : Old (row d) a) : Old (row d) (part d p e i a) :=
  pair_old (old_pad _ (old_ap (old_k _) ha)) (old_pad _ (receive_old hp he))

theorem part_act {p e : T n} (s : d.swap = false) (wp : Wraps p (amount d))
    (we : Wraps e (d.rest.length+1)) {vs : List Block} {v : Block}
    (ps : d.ps = vs ++ [v]) (a x : T n) :
    Conv (part d p e vs.length a ⬝ x) (eval x v ⬝ a) := by
  let T := receive d p e
  have m := act d (k ⬝ a) (pad vs.length T) x (T ⬝ eval x v) (by
    intro σ e ex
    rw [ps,feed_append,feed,feed,Body.term,sub,read,ex]
    exact .ap (finish (shift (e ▸ .refl _) (feed_count σ vs _))) (.refl _))
  have g := merge (Added.push (.same (.refl _)) (.refl _)) m
  have f := (Conv.ap (receive_act s wp e (eval x v)) (k_two a x)).trans (after wp _ _ _)
  rw [Nat.add_comm 1] at g
  exact finish (shift (f.trans (we _)) g)

theorem flip {p e : T (n+1)} (s : d.swap = false) (hp : Old (row d) p) (he : Old (row d) e)
    (wp : Wraps p (amount d)) (we : Wraps e (d.rest.length+1)) (ne : d.ps ≠ []) :
    Flip d n := by
  obtain ⟨vs,v,eq⟩ := (List.eq_nil_or_concat d.ps).resolve_left ne
  rw [List.concat_eq_append] at eq
  refine ⟨fun a => into d p (part d p e vs.length a) (degrees v),
    fun h => old_into hp (part_old hp he _ h) _,fun a x => ?_⟩
  exact (feed_into wp _ _ _).trans
    ((part_act s wp we eq _ _).trans (.ap (unpad _ _) (.refl _)))

end FrontierResearch.SingleFirst

import FrontierResearch.SingleCyclePrice

/-! A terminal pair of designated blocks and the exceptional two-pass prefix. -/
namespace FrontierResearch.SingleCycleBody
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleTimeBase
open SingleFollowHead (headK excludes obstruction)
open TriadRows (kr gr hole)
open LastBlock (last basis)
open SingleShape (Block dot)
open SingleShadowBase (same equal)
variable {c d x y : Row} {a b p t z q : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {w : Block} {v : V 3} {D : Int} {cut : Row → Bool}
open SingleCycleBase

open SingleCyclePrice

def core : Row := .fork gr (.fork kr hole)
def body (d : Row) (w : Block) : Row := .fork (.fork d (target w)) (target w)

def prefixOK (w : Block) (d : Row) :=
  price (token w) thd d [] 1 || (same d core && same (last w) hole)

theorem named (eq : same (last w) hole) : w=dot := by
  cases w with
  | leaf v => match v with | none => rfl
  | fork u v => contradiction

def Early (c : Row) (w : Block) (a b t z : Raw) (e r : List Raw) :=
  e.length ≤ r.length ∧
  (r.length ≤ e.length → ¬ Live c (.u ⋄ a ⋄ b) ∨ After c z (SingleCycleBase.T w t))

theorem coreCase (h : IH c dot N)
    (g : Walk c a b t core thd (SingleCycleBase.T dot t::SingleCycleBase.T dot t::e) r n)
    (act : On c t r m) (k : n<N) :
    Early c dot a b t (run a b t core) e r := by
  unfold core at g
  cases g with
  | left s => cases s
  | right p q =>
    cases q with
    | left s => cases s
    | right y z =>
      cases z
      have j := h p (.right y act) (by omega)
      have i := h y act (by omega)
      have d := j.1
      have v := i.1
      simp only [List.length_cons] at d
      refine ⟨by omega,fun he => ?_⟩
      rcases i.2.1 (by omega) with a'|u
      · have hk := (i.2.2 (by omega)).1
        have b' := (j.2.2 (by simp only [List.length_cons];omega)).2 rfl hk
        exact .inl (no_ap (no_ap noU a') b')
      exact .inr (SingleTimeBase.trans
        (weak j (by simp only [List.length_cons];omega)) (weaken u))

theorem early (h : IH c w N) (ok : fine w) (pre : prefixOK w d)
    (g : Walk c a b t d thd (SingleCycleBase.T w t::SingleCycleBase.T w t::e) r n)
    (act : On c t r m) (k : n<N) :
    Early c w a b t (run a b t d) e r := by
  rw [prefixOK,Bool.or_eq_true,Bool.and_eq_true] at pre
  rcases pre with v|⟨u,l⟩
  · have j := gain h (valid h ok) (SingleShadowTest.free _ _ _ _) g act k v
    simp only [List.length_cons] at j
    exact ⟨by omega,fun _ => by exfalso;omega⟩
  cases named l
  cases equal u
  exact coreCase h g act k

theorem earlier (h : IH c w N) (ok : fine w) (pre : prefixOK w d)
    (g : Walk c a b t (.fork d (target w)) thd (SingleCycleBase.T w t::e) r n)
    (act : On c t r m) (k : n<N) :
    Early c w a b t (run a b t d ⋄ SingleCycleBase.T w t) e r := by
  cases g with
  | left s =>
    rw [stable] at s
    obtain ⟨u,v⟩ := early h ok pre s act k
    refine ⟨u,fun z => ?_⟩
    exact (v z).imp_right (fun f => both f refl)
  | right p q =>
    have j := h p (along q act) (by omega)
    have i := (primary h ok q act (by omega)).1
    have d := j.1
    rw [List.length_cons] at d
    refine ⟨by omega,fun _ => .inr ?_⟩
    rw [stable] at j
    exact weak j (by rw [List.length_cons]; omega)

theorem whole (h : IH c w N) (ok : fine w) (pre : prefixOK w d)
    (fire : Step c (.u ⋄ a ⋄ b ⋄ t) (run a b t (body d w)))
    (g : Walk c a b t (body d w) thd e r n)
    (act : On c t r m) (k : n<N) :
    Bound c w (.u ⋄ a ⋄ b) t e r := by
  unfold body at g fire
  rw [run,run,stable] at fire
  cases g with
  | left s =>
    rw [stable] at s
    obtain ⟨u,v⟩ := earlier h ok pre s act k
    refine ⟨by omega,fun z => ?_,fun _ => by exfalso;omega⟩
    exact (v z).imp_right (fun f => before fire (both f refl))
  | right p q =>
    have j := h p (along q act) (by omega)
    obtain ⟨i,v⟩ := primary h ok q act (by omega)
    have z := j.1
    rw [run,stable] at j
    refine ⟨by omega,fun _ => .inr (before fire (weak j (by omega))),fun e => ?_⟩
    have head := (j.2.2 (by omega)).1
    refine ⟨SingleShadowBase.early (.more fire .done) head,fun he m _ => ?_⟩
    have := v he m
    omega

end FrontierResearch.SingleCycleBody

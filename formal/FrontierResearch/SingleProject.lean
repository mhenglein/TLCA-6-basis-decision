import FrontierResearch.SingleTrim

/-! One nested t application suffices given a long enough projection.
The composition law in this case uses two padded calls. -/
namespace FrontierResearch.SingleProject
open T SingleWire SingleMany SingleDepth SingleLength
open SingleSeries (pad list iter)
open TriadRows (Row)
open LastBlock (basis)

def H (m r : Nat) (p f g : T n) := call m 1 r g (call m 1 r f p)

theorem live {p g : T (n+1)} (a : Old (rule m 1 r) p) (b : Old (rule m 1 r) g) :
    Context (rule m 1 r) (fun f => H m r p f g) :=
  nest (f := call m 1 r g) (g := fun f => call m 1 r f p) (linear b)
    (.right (SingleSeries.old_pad _ a) (.left (old_u _) .hole))

theorem actH {p : T n} (w : Wraps p (r+1+(r+1))) (m : Nat) (f g x : T n) :
    Conv (H m r p f g ⬝ x) (f ⬝ (g ⬝ x)) := by
  have t := before (operands (p ⬝ (f ⬝ (g ⬝ x))) f (r+1)) (run m 1 r f p (g ⬝ x))
  have e := before (more t g (r+1)) (run m 1 r g (call m 1 r f p) x)
  have d := merge (Added.same (w _)) e
  rw [Nat.zero_add] at d
  exact zero (cancel _ 0 d)

theorem build (s : ∀ d, Has (rule m 1 r) n (d+1)) :
    Nonempty (Tools (rule m 1 r) n) := by
  obtain ⟨p,hp,w⟩ := s (r+1+r)
  obtain ⟨d,hd,v⟩ := s (m+r)
  obtain ⟨e,he,z⟩ := s (r+r)
  let L := SingleDelay.flip m 1 r d e
  have l : Context (rule m 1 r) L := SingleDelay.linear hd he
  have f : SinglePeel.Flip L := fun a x => SingleDelay.action (j := 0) (p := 0) v z a x k
  have hk : Old (rule m 1 r) (k : T (n+1)) := old_k _
  have i := plug (live hp hk) (plug l hk)
  refine ⟨⟨_,L,H m r p,i,fun h => plug l h,fun hb => live hp hb,
    fun ha hb => ready hb (old_call ha hp),?_,f,actH w m⟩⟩
  intro x
  exact (actH w m (L k) k x).trans ((f _ _).trans (k_two _ _))

theorem two (h : Has (rule m 1 0) n 2) :
    Nonempty (Tools (rule m 1 0) n) := by
  apply build
  intro d
  induction d with
  | zero => exact start _ _
  | succ d ih => exact increase h ih (by omega)

theorem tools (all : ∀ d, Has (rule m (j+1) r) n d) :
    Nonempty (Tools (rule m (j+1) r) n) := by
  cases j with
  | zero => exact build (fun d => all (d+1))
  | succ j => exact SingleTrim.build all

/-- After the first operand, ignore all but the last copy of K z. -/
theorem copies (all : ∀ n d, Has (rule m (j+1) r) n d) :
    Copies (rule m (j+1) r) := by
  intro n b h
  obtain ⟨w⟩ := tools (all n)
  obtain ⟨d,f,t⟩ := all n r
  have g := plug (w.linear h) f
  refine ⟨_,SingleSeries.old_pad m g,fun z => ?_⟩
  let a := k ⬝ z
  have x : Conv (iter a k (j+1)) z := k_two _ _
  have e : Conv (w.compose d b ⬝ iter a k (j+1)) (pad r (b ⬝ z)) :=
    (Conv.ap (.refl _) x).trans ((w.after _ _ _).trans (t _))
  exact (run m (j+1) r a _ k).trans
    (.ap ((carry e a r).trans (SingleSeries.drop _ _ _)) (.refl _))

theorem wider (large : r+2 < (j+1)*d) (h : Represents (basis (rule m (j+1) (r+1))) (target d)) :
    Complete (basis (rule m (j+1) (r+1))) := by
  have all := fun n => SingleSurplus.universal (supply h n) large
  exact enough (fun n => tools (all n)) (copies all)

/-- The entire two-list family. The first case is the equality boundary
J = R = 1. For R ≥ 2 any projection of depth d with Jd > R suffices. -/
theorem criterion (m j r : Nat) :
    let c := rule m (j+1) r
    Complete (basis c) ↔ Represents (basis c) (target ((r+1)/(j+1)+1)) := by
  dsimp only
  constructor
  · exact fun h => h _
  intro h
  cases r with
  | zero =>
    cases j with
    | zero => exact enough (fun n => two (supply h n)) (SingleSeries.copy m 0)
    | succ j => exact SinglePair.complete m j
  | succ r =>
    apply wider _ h
    change r+2 < (j+1)*((r+2)/(j+1)+1)
    rw [Nat.mul_succ]
    have e := Nat.mod_add_div (r+2) (j+1)
    have a := Nat.mod_lt (r+2) (show 0 < j+1 by omega)
    omega

theorem complete (m j r : Nat) (large : r < j) :
    Complete (basis (rule m (j+1) r)) := by
  cases r with
  | zero =>
    cases j with
    | zero => exact (Nat.lt_irrefl 0 large).elim
    | succ j => exact SinglePair.complete m j
  | succ r =>
    have all (n : Nat) := SingleSurplus.universal
      (start (rule m (j+1) (r+1)) n) (by rw [Nat.mul_one]; omega)
    exact enough (fun n => tools (all n)) (copies all)

end FrontierResearch.SingleProject

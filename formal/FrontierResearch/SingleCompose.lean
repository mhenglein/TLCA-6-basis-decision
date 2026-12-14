import FrontierResearch.SinglePeel

/-! The composition constructor and the closed positive theorem for
U t b x = b {t}^m (t^j x) t when j ≥ 2 and gcd(j−1,m+2) = 1. -/
namespace FrontierResearch.SingleCompose
open T SingleWire SingleSeries SinglePeel
open LastBlock (basis)

def tower (Q : T n → T n) (a : T n) : Nat → T n
  | 0 => a
  | j+1 => Q (tower Q a j)

theorem older {Q : T (n+1) → T (n+1)} (q : Context c Q) {a : T (n+1)}
    (h : Old c a) (j : Nat) : Old c (tower Q a j) := by
  induction j with
  | zero => exact h
  | succ _ ih => exact plug q ih

theorem roll (a x : T n) (j : Nat) : iter a x (j+1) = iter a (a ⬝ x) j := by
  induction j with
  | zero => rfl
  | succ _ ih => exact congrArg (T.ap a) ih

theorem under {x y : T n} (h : Conv x y) (a : T n) (j : Nat) :
    Conv (iter a x j) (iter a y j) := by
  induction j with
  | zero => exact h
  | succ _ ih => exact .ap (.refl _) ih

def Delay (Q : T n → T n) := ∀ a x y, Conv (Q a ⬝ x ⬝ y) (a ⬝ x)

theorem pop {Q L : T n → T n} (h : Flip L) (s : Delay Q) (b g x : T n) (j : Nat) :
    Conv (iter (L b) (tower Q g j ⬝ x) j) (g ⬝ x) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    rw [roll]
    exact (under ((h _ _).trans (s _ _ _)) _ _).trans ih

theorem recover {Q L : T n → T n} (h : Flip L) (s : Delay Q) (m j : Nat) (g x : T n) :
    Conv (iter (front m L (tower Q g j)) (u (rule m (j+2)) ⬝ x) (j+2)) (g ⬝ x) := by
  let a := tower Q g j
  let b := pad (m+1) a
  let v := u (rule m (j+2)) ⬝ x
  have k : Conv (L b ⬝ (L b ⬝ v)) (a ⬝ x) :=
    (h _ _).trans (strip h m (j+2) a x b)
  rw [roll,roll]
  exact (under k _ _).trans (pop h s b g x j)

theorem compose {G Q L : T n → T n} (h : Flip L) (s : Delay Q) (m j : Nat)
    (o : ∀ a x, Conv (G a ⬝ x) (a ⬝ (u (rule m (j+2)) ⬝ x))) (f g x : T n) :
    Conv (G (call m (j+2) (front m L (tower Q g j)) (Q f)) ⬝ x) (f ⬝ (g ⬝ x)) :=
  (o _ _).trans ((run _ _ _ _ _).trans
    ((s _ _ _).trans (.ap (.refl _) (recover h s m j g x))))

theorem build {L : T (n+1) → T (n+1)} (l : Context (rule m (j+2)) L) (h : Flip L)
    {i : T (n+1)} (v : Old (rule m (j+2)) i) (e : ∀ x, Conv (i ⬝ x) x) :
    Nonempty (Tools (rule m (j+2)) n) := by
  obtain ⟨G,g,r,o⟩ := one l h v e
  let Q := fun a => G (front m L a)
  have q : Context (rule m (j+2)) Q := nest g (linear l m)
  have d : Delay Q := fun a x y =>
    (Conv.ap (o _ _) (.refl _)).trans (strip h m (j+2) a x y)
  let R := fun b => front m L (tower Q b j)
  have w {b} (hb : Old (rule m (j+2)) b) : Old (rule m (j+2)) (R b) :=
    plug (f := front m L) (linear l m) (older q hb j)
  refine ⟨⟨i,L,(fun a b => G (call m (j+2) (R b) (Q a))),v,fun ha => plug l ha,
    ?_,?_,e,h,compose h d m j o⟩⟩
  · intro b hb
    exact nest g (nest (call_context _ _ (w hb)) q)
  · intro a b ha hb
    exact r (old_call (w hb) (plug q ha))

/-- j+2 nested unary t applications, m separate t arguments in front
and exactly one at the end. The gcd test is sufficient. -/
theorem complete (m j : Nat) (cop : Nat.gcd (j+1) (m+2) = 1) :
    Complete (basis (rule m (j+2))) := by
  apply enough _ (copy m (j+1))
  intro n
  obtain ⟨L,l,h⟩ := SingleAppend.exchange n m j cop
  obtain ⟨i,v,e⟩ := SingleAppend.identity n m j cop
  exact build (L := L) l h v e

theorem double (m : Nat) : Complete (basis (rule m 2)) :=
  complete m 0 (Nat.gcd_one_left _)

end FrontierResearch.SingleCompose

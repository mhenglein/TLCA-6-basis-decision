import FrontierResearch.SingleDelay

/-! Recover G a acting on x as a (U x), even with additional
trailing t slots. Delayed exchange accounts for the extra operands. -/
namespace FrontierResearch.SingleTrim
open T SingleWire SingleMany SingleDelay SingleDepth
open SingleSeries (pad list iter)
open TriadRows (Row)

def Peel (c : Row) (n d : Nat) :=
  ∃ G : T (n+1) → T (n+1), Context c G ∧
    (∀ {a}, Old c a → Exposes c (G a)) ∧
    ∀ a x, Conv (G a ⬝ x) (a ⬝ iter (u c) x d)

theorem start {L : T (n+1) → T (n+1)}
    (l : Context (rule m (j+1) r) L) (h : Delayed r L) :
    Peel (rule m (j+1) r) n j := by
  let c := rule m (j+1) r
  have hu : Old c (u c : T (n+1)) := old_u _
  refine ⟨_,nest (SingleMany.linear hu) (head_context l m r),fun {a} ha =>
    ready hu (plug (head_context l m r) ha),fun a x => ?_⟩
  exact (run m _ _ _ _ _).trans (peel h m (j+1) r a (iter (u c) x j) _)

theorem shorten {L : T (n+1) → T (n+1)} (l : Context (rule m j r) L) (h : Delayed r L)
    {i : T (n+1)} (v : Old (rule m j r) i) (e : ∀ x, Conv (i ⬝ x) x)
    (w : Peel (rule m j r) n (d+1)) : Peel (rule m j r) n d := by
  obtain ⟨G,g,_,t⟩ := w
  refine ⟨_,nest (SingleMany.linear v) (nest g (head_context l m r)),fun {a} ha =>
    ready v (plug g (plug (head_context l m r) ha)),fun a x => ?_⟩
  have p := (Conv.ap (.refl (G (front m r L a))) (SinglePeel.fixed e x j)).trans (t _ x)
  exact (run _ _ _ _ _ _).trans ((carry p _ _).trans
    (peel h m j r a (iter (u (rule m j r)) x d) i))

theorem one (all : ∀ d, Has (rule m (j+2) r) n d) :
    Peel (rule m (j+2) r) n 1 := by
  obtain ⟨L,l,h⟩ := exchange all r
  obtain ⟨i,v,e⟩ := all 0
  suffices ∀ d k : Nat, d+k = j+1 → Peel (rule m (j+2) r) n d from this 1 j (by omega)
  intro d k
  induction k generalizing d with
  | zero =>
    intro eq
    rw [show d = j+1 by omega]
    exact start l h
  | succ k ih =>
    intro eq
    exact shorten l h v e (ih (d+1) (by omega))

theorem unroll {Q : T n → T n} (s : SingleCompose.Delay Q) (f x y : T n) (r : Nat) :
    Conv (list (SingleCompose.tower Q f r ⬝ x) y r) (f ⬝ x) := by
  induction r with
  | zero => exact .refl _
  | succ r ih =>
    rw [first]
    exact (carry (s _ _ _) _ _).trans ih

theorem power {Q : T (n+1) → T (n+1)} (q : Context c Q) (r : Nat) :
    Context c (fun a => SingleCompose.tower Q a r) := by
  induction r with
  | zero => exact .hole
  | succ _ ih => exact nest (f := Q) q ih

open SingleCompose (Delay tower under pop)

theorem recover {Q L : T n → T n} (h : Delayed 0 L) (s : Delay Q)
    (m j r : Nat) (g x : T n) :
    Conv (iter (front m r L (tower Q g j)) (u (rule m (j+2) r) ⬝ x) (j+2)) (g ⬝ x) := by
  let a := tower Q g j
  let b := pad (m+r+1) a
  let v := u (rule m (j+2) r) ⬝ x
  have eq : SinglePeel.Flip L := fun p y => h p y k
  have w : Conv (L b ⬝ (L b ⬝ v)) (a ⬝ x) :=
    (eq _ _).trans (peel h m (j+2) r a x b)
  rw [SingleCompose.roll,SingleCompose.roll]
  exact (under w _ _).trans (pop eq s b g x j)

theorem compose {G Q L : T n → T n} (h : Delayed 0 L) (s : Delay Q) (m j r : Nat)
    (o : ∀ a x, Conv (G a ⬝ x) (a ⬝ (u (rule m (j+2) r) ⬝ x))) (f g x : T n) :
    Conv (G (call m (j+2) r (front m r L (tower Q g j)) (tower Q f (r+1))) ⬝ x)
      (f ⬝ (g ⬝ x)) :=
  (o _ _).trans ((run _ _ _ _ _ _).trans
    ((unroll s _ _ _ _).trans (.ap (.refl _) (recover h s m j r g x))))

theorem build (all : ∀ d, Has (rule m (j+2) r) n d) :
    Nonempty (Tools (rule m (j+2) r) n) := by
  obtain ⟨L,l,h⟩ := exchange all 0
  obtain ⟨i,v,e⟩ := all 0
  obtain ⟨G,g,b,o⟩ := one all
  let Q := fun a => G (front m r L a)
  have q : Context (rule m (j+2) r) Q := nest g (head_context l m r)
  have d : Delay Q := fun a x y =>
    (Conv.ap (o _ _) (.refl _)).trans (peel h m (j+2) r a x y)
  let R := fun t => front m r L (tower Q t j)
  have w {t} (ht : Old (rule m (j+2) r) t) : Old (rule m (j+2) r) (R t) :=
    plug (f := front m r L) (head_context l m r) (SingleCompose.older q ht j)
  refine ⟨⟨i,L,(fun a t => G (call m (j+2) r (R t) (tower Q a (r+1)))),v,
    fun ha => plug l ha,?_,?_,e,(fun a x => h a x k),compose h d m j r o⟩⟩
  · intro t ht
    exact nest g (nest (SingleMany.linear (w ht)) (power q (r+1)))
  · intro a t ha ht
    exact b (old_call (w ht) (SingleCompose.older q ha (r+1)))

end FrontierResearch.SingleTrim

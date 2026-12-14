import FrontierResearch.SingleAll

/-! Pack a bounded number of operands in an iterated Church pair.
The arity bound here belongs to the given body, never to its programs. -/
namespace FrontierResearch.SingleMarker
open T SingleWire
open TriadRows (Row)
open LastBlock (basis)

structure Kit (c : Row) (n : Nat) where
  w : Tools c n
  b : T (n+1)
  t : T (n+1)
  hb : Old c b
  ht : Old c t
  compose : ∀ f g x, Conv (b ⬝ f ⬝ g ⬝ x) (f ⬝ (g ⬝ x))
  turn : ∀ f x, Conv (t ⬝ f ⬝ x) (x ⬝ f)

structure Pair (c : Row) (n : Nat) where
  p : T (n+1)
  hp : Old c p
  pair : ∀ z y r, Conv (p ⬝ z ⬝ y ⬝ r) (r ⬝ z ⬝ y)

variable {n : Nat} {c : Row}

theorem make_pair (s : Kit c n) : Nonempty (Pair c n) := by
  have h : Context c (fun z => s.b ⬝ (s.t ⬝ (s.t ⬝ z)) ⬝ (s.b ⬝ s.b ⬝ s.t)) :=
    .right (old_ap (old_ap s.hb s.hb) s.ht) (.left s.hb (.left s.ht (.left s.ht .hole)))
  obtain ⟨p,hp,q⟩ := abstract_one s.w h
  refine ⟨⟨p,hp,fun z y r => ?_⟩⟩
  have a := (Conv.ap (q z) (.refl y)).trans ((s.compose _ _ _).trans
    ((s.turn _ _).trans (.ap (s.compose _ _ _) (.refl _))))
  exact (Conv.ap a (.refl r)).trans ((s.compose _ _ _).trans
    ((s.turn _ _).trans (.ap (s.turn _ _) (.refl _))))

def mark (s : Kit c n) (p : Pair c n) : Nat → T (n+1)
  | 0 => s.w.ident
  | j+1 => s.b ⬝ (s.b ⬝ mark s p j) ⬝ p.p

theorem mark_old (s : Kit c n) (p : Pair c n) (j : Nat) :
    Old c (mark s p j) := by
  induction j with
  | zero => exact s.w.keep
  | succ _ ih => exact old_ap (old_ap s.hb (old_ap s.hb ih)) p.hp

theorem mark_step (s : Kit c n) (p : Pair c n) (j : Nat) (z a : T (n+1)) :
    Conv (mark s p (j+1) ⬝ z ⬝ a) (mark s p j ⬝ (p.p ⬝ z ⬝ a)) :=
  (Conv.ap (s.compose _ _ _) (.refl _)).trans (s.compose _ _ _)

theorem peel (s : Kit c n) (p : Pair c n) (j : Nat) :
    ∃ d, Old c d ∧ ∀ z, Conv (d ⬝ (mark s p j ⬝ z)) z := by
  induction j with
  | zero =>
    exact ⟨_,s.w.keep,fun z => (s.w.identity _).trans (s.w.identity z)⟩
  | succ j ih =>
    obtain ⟨e,he,q⟩ := ih
    have h : Context c (fun x => e ⬝ (x ⬝ k) ⬝ k) :=
      .right (old_k c) (.left he (.right (old_k c) .hole))
    obtain ⟨d,hd,t⟩ := abstract_one s.w h
    refine ⟨d,hd,fun z => (t _).trans ?_⟩
    have r := (Conv.ap (.refl e) (mark_step s p j z k)).trans (q _)
    exact (Conv.ap r (.refl _)).trans ((p.pair _ _ _).trans (k_two _ _))

end FrontierResearch.SingleMarker

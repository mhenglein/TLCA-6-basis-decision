import FrontierResearch.SinglePayload

/-! Project one marked leaf, or use a receiver for the first fork at
which two selections diverge. All decoders are ordinary application trees. -/
namespace FrontierResearch.SingleRead
open T SingleWire SingleMarker SinglePayload
open TriadRows (Row)
open SingleFour (size)

def Reads (c : Row) (src target : T (n+1) → T (n+1)) :=
  ∃ d, Old c d ∧ ∀ z, Conv (d ⬝ src z) (target z)

variable {n : Nat} {c : Row} {a b e r : T (n+1) → T (n+1)}
    {f g : T (n+1)} (s : Kit c n) (p : Pair c n)

theorem chain (s : Kit c n) (x : Reads c a b) (y : Reads c b r) : Reads c a r := by
  obtain ⟨u,hu,h⟩ := x
  obtain ⟨v,hv,q⟩ := y
  exact ⟨_,old_ap (old_ap s.hb hv) hu,fun z =>
    (s.compose v u _).trans ((Conv.ap (.refl _) (h z)).trans (q z))⟩

theorem left (s : Kit c n) (p : Pair c n) (x : Reads c a r) :
    Reads c (fun z => p.p ⬝ a z ⬝ b z) r := by
  obtain ⟨d,hd,h⟩ := x
  have y : Context c (fun u => d ⬝ (u ⬝ k)) :=
    .left hd (.right (old_k _) .hole)
  obtain ⟨v,hv,t⟩ := abstract_one s.w y
  exact ⟨_,hv,fun z => (t _).trans
    ((Conv.ap (.refl _) ((p.pair _ _ _).trans (k_two _ _))).trans (h z))⟩

theorem right (s : Kit c n) (p : Pair c n) (x : Reads c b r) :
    Reads c (fun z => p.p ⬝ a z ⬝ b z) r := by
  obtain ⟨d,hd,h⟩ := x
  have y : Context c (fun u => d ⬝ (u ⬝ (k ⬝ s.w.ident))) :=
    .left hd (.right (old_ap (old_k _) s.w.keep) .hole)
  obtain ⟨v,hv,t⟩ := abstract_one s.w y
  refine ⟨v,hv,fun z => (t _).trans ?_⟩
  have q := (p.pair (a z) (b z) (k ⬝ s.w.ident)).trans
    ((Conv.ap (k_two _ _) (.refl _)).trans (s.w.identity _))
  exact (Conv.ap (.refl _) q).trans (h z)

theorem both (s : Kit c n) (p : Pair c n) (x : Reads c a r) (y : Reads c b e) :
    Reads c (fun z => p.p ⬝ a z ⬝ b z) (fun z => r z ⬝ e z) := by
  obtain ⟨u,hu,h⟩ := x
  obtain ⟨v,hv,q⟩ := y
  have t : Context c (fun l => s.b ⬝ (u ⬝ l) ⬝ v) :=
    .right hv (.left s.hb (.left hu .hole))
  obtain ⟨d,hd,w⟩ := abstract_one s.w t
  refine ⟨_,old_ap s.ht hd,fun z => (s.turn d _).trans ((p.pair _ _ _).trans ?_)⟩
  exact (Conv.ap (w _) (.refl _)).trans
    ((s.compose _ _ _).trans (.ap (h z) (q z)))

variable {i : V 3} {m : Nat} {t : Row}

theorem recover (s : Kit c n) (p : Pair c n) (h : size t ≤ m) :
    Reads c (fun z => value s p i m z t) (fun z => data s p i m z t) := by
  obtain ⟨d,hd,e⟩ := peel s p (m-arity t)
  exact ⟨_,hd,fun z => (Conv.ap (.refl d) (unpack s p i m z t h)).trans (e _)⟩

theorem single (s : Kit c n) (p : Pair c n) (h : size t ≤ m)
    (v : 1 ≤ hits i t) (hf : Old c f) :
    Reads c (fun z => data s p i m z t) (fun z => f ⬝ z) := by
  induction t with
  | leaf a =>
    cases q : focus i a with
    | false => simp [hits,q] at v
    | true =>
      refine ⟨_,hf,fun z => ?_⟩
      simp only [data,label,q,↓reduceIte]
      exact .refl _
  | fork a b x y =>
    rw [hits] at v
    rw [size] at h
    by_cases j : 1 ≤ hits i a
    · exact left s p (x (by omega) j)
    · have w : size b ≤ m := by omega
      exact right s p (chain s (recover s p w) (y w (by omega)))

theorem double (s : Kit c n) (p : Pair c n) (h : size t ≤ m)
    (v : 2 ≤ hits i t) (hf : Old c f) (hg : Old c g) :
    Reads c (fun z => data s p i m z t) (fun z => f ⬝ z ⬝ (g ⬝ z)) := by
  induction t with
  | leaf a =>
    rw [hits] at v
    split at v <;> contradiction
  | fork a b x y =>
    rw [hits] at v
    rw [size] at h
    have ha : size a ≤ m := by omega
    have hb : size b ≤ m := by omega
    by_cases j : 2 ≤ hits i a
    · exact left s p (x ha j)
    by_cases l : 2 ≤ hits i b
    · exact right s p (chain s (recover s p hb) (y hb l))
    exact both s p (single s p ha (by omega : 1 ≤ hits i a) hf)
      (chain s (recover s p hb) (single s p hb (by omega : 1 ≤ hits i b) hg))

theorem sufficient (v : repeated c) (build : ∀ n, Nonempty (Kit c n)) :
    Complete (LastBlock.basis c) := by
  obtain ⟨i,twice⟩ := v
  apply RankOpen.enough (.tail _ (.head _))
  intro n f g tf tg
  obtain ⟨s⟩ := build n
  obtain ⟨p⟩ := make_pair s
  have hf : Old c (wk f) := ⟨_,tf,rfl⟩
  have hg : Old c (wk g) := ⟨_,tg,rfl⟩
  have le := Nat.le_refl (size c)
  obtain ⟨d,hd,decode⟩ := chain s (recover s p le) (double s p le twice hf hg)
  obtain ⟨a,ha,runA⟩ := abstract_one s.w (.left hd (inputs s p i (size c)))
  apply close_under (s.w.open_body ha s.w.keep)
  let z : T (n+1) := var none
  exact (s.w.after a s.w.ident z).trans ((Conv.ap (.refl _) (s.w.identity z)).trans
    ((runA z).trans ((Conv.ap (.refl _) (SinglePayload.run s p i (size c) z)).trans
      (decode z))))

end FrontierResearch.SingleRead

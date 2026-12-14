import FrontierResearch.SingleDepth
import FrontierResearch.SingleThree

/-! Trailing blocks with a final bare inner input. Cancelling both
leading lists gives b (a x) followed by the unchanged trailing list.
Keep its first operand and count the rest. -/
namespace FrontierResearch.SingleTail
open T SingleShape SingleWire SingleLength SingleDepth
open SingleSeries (pad old_pad pad_context)
open SingleRetract (eval degrees)
open TriadRows (Row)
open LastBlock (last feed basis)

structure Form where
  swap : Bool
  ps : List Block
  qs : List Block
  first : Block
  rest : List Block

def row (d : Form) := SingleShape.nest d.swap d.ps (d.qs ++ [dot]) (d.first :: d.rest)

def pair (d : Form) (a b : T n) :=
  if d.swap then u (row d) ⬝ a ⬝ b else u (row d) ⬝ b ⬝ a

def call (d : Form) (a b : T n) := pair d (pad d.qs.length a) (pad d.ps.length b)

theorem pair_ready {a b : T (n+1)} (ha : Old (row d) a) (hb : Old (row d) b) :
    Exposes (row d) (pair d a b) := by
  unfold pair
  split
  · exact expose_u ha hb
  · exact expose_u hb ha

theorem pair_old {a b : T (n+1)} (ha : Old (row d) a) (hb : Old (row d) b) :
    Old (row d) (pair d a b) := by
  obtain ⟨_,t,e,_⟩ := pair_ready ha hb
  exact ⟨_,t,e⟩

theorem ready {a b : T (n+1)} (ha : Old (row d) a) (hb : Old (row d) b) :
    Exposes (row d) (call d a b) := pair_ready (old_pad _ ha) (old_pad _ hb)

theorem old_call {a b : T (n+1)} (ha : Old (row d) a) (hb : Old (row d) b) :
    Old (row d) (call d a b) := pair_old (old_pad _ ha) (old_pad _ hb)

theorem linear {b : T (n+1)} (h : Old (row d) b) :
    Context (row d) (fun a => call d a b) := by
  unfold call pair
  cases e : d.swap
  · exact .left (old_ap (old_u _) (old_pad _ h)) (pad_context _ _)
  · exact .right (old_pad _ h) (.left (old_u _) (pad_context _ _))

theorem shift {y z v : T n} (e : Conv y z) (h : Added y i v) : Added z i v := by
  have t := merge (Added.same e) h
  rw [Nat.zero_add] at t
  exact t

theorem finish {x y : T n} (h : Added (pad d x) d y) : Conv y x := zero (cancel d 0 h)

theorem read (σ : V 3 → T n) (p : Block) :
    sub σ (last p).term = eval (σ none) p := by
  induction p with
  | leaf => rfl
  | fork _ _ h g => rw [last,Body.term,sub,eval,h,g]

theorem feed_count (σ : V 3 → T n) (ps : List Block) (c : Row) :
    Added (sub σ c.term) ps.length (sub σ (feed c ps).term) := by
  induction ps generalizing c with
  | nil => exact .same (.refl _)
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact merge (.push (.same (.refl _)) (.refl _)) (ih (.fork c (last p)))

theorem act (d : Form) (a b x : T n) (l : T n)
    (outer : ∀ σ : V 3 → T n, sub σ (letter d.swap).term = b → σ none = x →
      Conv (sub σ (feed (letter d.swap) d.ps).term) l) :
    Added (l ⬝ (a ⬝ x) ⬝ eval x d.first) d.rest.length
      (pair d (pad d.qs.length a) b ⬝ x) := by
  have aux (y z : T n) (σ : V 3 → T n) (eq : σ = cons x (cons z (cons y Empty.elim)))
      (ho : sub σ (letter d.swap).term = b)
      (hi : sub σ (letter (!d.swap)).term = pad d.qs.length a) :
      Added (l ⬝ (a ⬝ x) ⬝ eval x d.first) d.rest.length
        (u (row d) ⬝ y ⬝ z ⬝ x) := by
    have ex : σ none = x := by rw [eq]; rfl
    have e := (Conv.ap (RankPack.two (row d).term y z) (.refl x)).trans
      (Conv.beta (row d).term x (cons z (cons y Empty.elim)))
    rw [← eq] at e
    have inner := finish (shift (show Conv (sub σ (letter (!d.swap)).term)
      (pad d.qs.length a) from hi ▸ .refl _) (feed_count σ d.qs _))
    apply before _ e
    unfold row SingleShape.nest
    rw [feed_append,feed,feed,feed]
    apply shift _ (feed_count σ d.rest _)
    rw [Body.term,sub,Body.term,sub,Body.term,sub,read,read,ex]
    exact .ap (.ap (outer σ ho ex) (.ap inner (.refl _))) (.refl _)
  unfold pair
  split
  next e => exact aux _ _ _ rfl (by rw [e]; rfl) (by rw [e]; rfl)
  next e =>
    have v : d.swap = false := Bool.eq_false_iff.mpr e
    exact aux _ _ _ rfl (by rw [v]; rfl) (by rw [v]; rfl)

theorem run (d : Form) (a b x : T n) :
    Added (b ⬝ (a ⬝ x) ⬝ eval x d.first) d.rest.length (call d a b ⬝ x) :=
  act d a _ x b fun σ e _ => finish (shift (e ▸ .refl _) (feed_count σ d.ps _))

theorem all (d : Form) (a b x : T n) :
    Added (b ⬝ (a ⬝ x)) (d.rest.length+1) (call d a b ⬝ x) := by
  rw [Nat.add_comm]
  exact merge (.push (.same (.refl _)) (.refl _)) (run d a b x)

theorem unpad (p : Block) (z : T n) : Conv (eval (pad (degrees p) z) p) z := by
  have same (d : Nat) : pad d z = LastBlock.delay z d := by
    induction d with
    | zero => rfl
    | succ d ih => rw [SingleSeries.pad_succ,LastBlock.delay,ih]
  rw [same]
  exact SingleRetract.unpad p z

theorem pad_conv {x y : T n} (h : Conv x y) (i : Nat) : Conv (pad i x) (pad i y) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact .ap (.refl _) ih

theorem increase (a : Has (row d) n (d.rest.length+2)) (b : Has (row d) n j) :
    Has (row d) n (j+1) := by
  obtain ⟨p,hp,fp⟩ := a
  obtain ⟨q,hq,fq⟩ := b
  refine ⟨_,old_call hp hq,fun x => ?_⟩
  have e := (fq (p ⬝ x)).trans (pad_conv (fp x) j)
  rw [← pad_add,show j+(d.rest.length+2) = d.rest.length+1+(j+1) by omega] at e
  exact remove _ _ (shift e (all _ _ _ x))

theorem depths (a : Has (row d) n (d.rest.length+2)) (j : Nat) : Has (row d) n (j+1) := by
  induction j with
  | zero => exact start _ _
  | succ j ih => exact increase a ih

end FrontierResearch.SingleTail

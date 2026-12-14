import FrontierResearch.SingleCascade

/-! Place C₀(x) = x, Cᵢ₊₁(x) = (x x) Cᵢ(x) in the inner list.
For h ≥ 7 the pair K, U a b x = b (a Cₕ(x) x) x is complete.
The raw call U K K extracts Cₕ. Padding the first argument with K
also gives the action b (a x) x used to construct its input. -/
namespace FrontierResearch.SingleInside
open T SingleWire SingleLength
open SingleShape (dot)
open SingleSeries (pad)
open SingleCascade (cascade R A extra push arg)
open LastBlock (basis)

def form (h : Nat) : SingleTail.Form := ⟨true, [], [cascade h], dot, []⟩
def rule (h : Nat) : TriadRows.Row := SingleTail.row (form h)

theorem rule_eq (h : Nat) : rule h =
    .fork (.fork TriadRows.gr
      (.fork (.fork TriadRows.kr (LastBlock.last (cascade h))) TriadRows.hole))
      TriadRows.hole := rfl

variable {n : Nat}
abbrev U (h : Nat) : T n := u (rule h)
abbrev w (h : Nat) (a : T n) := U h ⬝ (k ⬝ a)
abbrev v (h : Nat) (a b : T n) := w h a ⬝ b
def G (h : Nat) : T n := U h ⬝ k ⬝ k

theorem read (h : Nat) (x : T n) : Conv (G h ⬝ x) (R h x) := by
  let σ : V 3 → T n := cons x (cons k (cons k Empty.elim))
  have e : Conv (G h ⬝ x)
      (k ⬝ (k ⬝ sub σ (LastBlock.last (cascade h)).term ⬝ x) ⬝ x) :=
    (push (RankPack.two (rule h).term k k) x).trans (Conv.beta (rule h).term x _)
  rw [SingleTail.read] at e
  exact e.trans ((k_two _ _).trans (k_two _ _))

theorem act (h : Nat) (a b x : T n) : Conv (v h a b ⬝ x) (b ⬝ (a ⬝ x) ⬝ x) :=
  zero (SingleTail.run (form h) a b x)

def carrier (h : Nat) (y : T n) := v h (w h (k ⬝ A)) (U h ⬝ y)
abbrev box (h : Nat) (c : T n) := carrier h (pad 2 c)

theorem open_box (h : Nat) (c x : T n) : Conv (box h c ⬝ x) (x ⬝ A ⬝ c ⬝ x) := by
  have m : Conv (v h (k ⬝ A) x ⬝ c) (x ⬝ A ⬝ c) :=
    (act _ _ _ _).trans (push (arg _ (k_two _ _)) _)
  exact (act _ _ _ _).trans ((act _ _ _ _).trans
    (push ((arg _ (k_two _ _)).trans m) _))

theorem square (h : Nat) (c : T n) : Conv (box h c ⬝ box h c) k := by
  have e := (open_box h c (box h c)).trans (push (push (open_box h c A) _) _)
  exact remove 5 0 (x := k) (before
    (extra (extra (extra (extra (extra (.same (.refl A)) _) _) _) _) _) e)

theorem wrappers (h i : Nat) (c : T n) : Conv (R i (box h c)) (pad i (box h c)) := by
  induction i with
  | zero => exact .refl _
  | succ i ih => exact .ap (square _ _) ih

def chain (h : Nat) : Nat → T n
  | 0 => v h (U h) (v h (w h (w h (k ⬝ A))) (G h))
  | i+1 => v h k (chain h i)

theorem count (h i : Nat) (x : T n) :
    Added (R h (carrier h (pad i x))) (i+2) (chain h i ⬝ x) := by
  induction i generalizing x with
  | zero => exact .push (.push (.same (read _ _)) (act _ _ _ _)) (act _ _ _ _)
  | succ i ih =>
    have e := ih (k ⬝ x)
    rw [← show pad (i+1) x = pad i (k ⬝ x) from pad_add i 1 x] at e
    exact .push e (act _ _ _ _)

/-- One K stores the payload and a second K pads the first slot of U.
The d+2 applications of K and two fixed calls leave d+4 operands to remove. -/
theorem store (d : Nat) (x : T n) :
    Conv (chain (d+4) (d+2) ⬝ x) (box (d+4) (pad d x)) := by
  have e := count (d+4) (d+2) x
  exact remove (d+4) 0 (SingleTail.shift (wrappers (d+4) (d+4) (pad d x)) e)

def D (s : Nat) : T n := v (s+5) (chain (s+5) (s+3)) (w (s+5) (k ⬝ (k ⬝ k)))

/-- Supplying K K to the stored box returns the payload with one
extra operand, leaving depth s when h = s+5. -/
theorem projection (s : Nat) : Wraps (D (n := n) s) s := by
  intro x
  let h := s+5
  let c := pad (s+1) x
  let z := k ⬝ (k : T n)
  have a : Conv (D s ⬝ x) (box h c ⬝ z ⬝ x) :=
    (act _ _ _ _).trans ((act _ _ _ _).trans (push (.ap (store (s+1) x) (k_two _ _)) _))
  have b : Conv (D s ⬝ x) (k ⬝ c ⬝ z ⬝ x) :=
    a.trans ((push (open_box h c z) _).trans (push (push (push (k_two _ _) _) _) _))
  exact b.trans ((push (k_two _ _) _).trans (k_two _ _))

/- The witness for a depth has two operands of U before the final
abstraction. This gives a lambda to close over the fresh variable. -/
def Depth (h d : Nat) :=
  ∃ p : T 1, Old (rule h) p ∧ Exposes (rule h) p ∧ Wraps p d

variable {h i d : Nat} {a b : T 1}

theorem old_w (ha : Old (rule h) a) : Old (rule h) (w h a) :=
  old_ap (old_u _) (old_ap (old_k _) ha)

theorem old_v (ha : Old (rule h) a) (hb : Old (rule h) b) : Old (rule h) (v h a b) :=
  old_ap (old_w ha) hb

theorem provide (ha : Old (rule h) a) (hb : Old (rule h) b) (e : Wraps (v h a b) d) :
    Depth h d := ⟨_,old_v ha hb,expose_u (old_ap (old_k _) ha) hb,e⟩

theorem old_G (h : Nat) : Old (rule h) (G (n := 1) h) :=
  old_ap (old_ap (old_u _) (old_k _)) (old_k _)

theorem old_chain (h i : Nat) : Old (rule h) (chain (n := 1) h i) := by
  induction i with
  | zero =>
    exact old_v (old_u _) (old_v
      (old_w (old_w (SingleSeries.old_pad 6 (old_k _)))) (old_G _))
  | succ i ih => exact old_v (old_k _) ih

theorem initial (s : Nat) : Depth (s+5) s :=
  provide (old_chain _ _) (old_w (SingleSeries.old_pad 2 (old_k _))) (projection s)

theorem lower (s : Depth h (i+1+d)) (hb : Old (rule h) b) (e : Increases b i) :
    Depth h d := by
  obtain ⟨p,hp,_,f⟩ := s
  apply provide hp hb
  intro x
  exact remove (i+1) d (before (extra (e (pad (i+1+d) x)) _) ((act _ _ _ _).trans
    (push (arg b (f x)) _)))

theorem down_three (s : Depth (h+1) (3+d)) : Depth (h+1) d :=
  lower s (old_G _) (fun x =>
    before (extra (extra (.same (.refl x)) _) _) (read (h+1) x))

theorem down_four (s : Depth h (4+d)) : Depth h d := by
  have t : Old (rule h) (box (n := 1) h k) :=
    old_v (old_w (SingleSeries.old_pad 6 (old_k _))) (old_w (SingleSeries.old_pad 1 (old_k _)))
  exact lower s t (fun x =>
    before (extra (extra (extra (.same (.refl x)) _) _) _) (open_box h k x))

theorem double (s : Depth h (d+1)) : Depth h (2*d+1) := by
  obtain ⟨p,hp,_,f⟩ := s
  apply provide hp hp
  intro x
  have e := (f (p ⬝ x)).trans (SingleTail.pad_conv (f x) (d+1))
  rw [← pad_add,show d+1+(d+1) = 1+(2*d+1) by omega] at e
  exact remove 1 (2*d+1) (.push (.same e) (act _ _ _ _))

/-- Lower by three until the remaining depth is two, three or four.
Depth three goes through five, and depth four goes through seven. -/
theorem reduce : ∀ i, Depth (h+1) (i+2) → Depth (h+1) 2
  | 0, s => s
  | 1, s => down_three (double s)
  | 2, s => down_three (double (down_four (double s)))
  | i+3, s => reduce i (down_three (by rw [show 3+(i+2) = i+3+2 by omega]; exact s))

theorem two (h : Nat) (p : 7 ≤ h) : Depth h 2 := by
  have e : h = h-7+7 := by omega
  rw [e]
  exact reduce (h-7) (initial (h-7+2))

theorem projection_closed (s : Depth h d) :
    Represents (basis (rule h)) (SingleDepth.target d) := by
  obtain ⟨p,_,e,w⟩ := s
  obtain ⟨q,t,v⟩ := close_under e (w (var none))
  have b := Last.closed (.tail _ (.head _)) t
  rw [show (Last.shut : V 0 → T 0) = (fun i => var (id i)) by
    funext i; exact Empty.elim i,sub_renaming,ren_id] at b
  exact ⟨q,b,v⟩

/-- For every h ≥ 7 the primitives K and U a b x = b (a Cₕ(x) x) x
form a basis for closed untyped β-conversion. -/
theorem complete (h : Nat) (p : 7 ≤ h) : Complete (basis (rule h)) :=
  (SingleCriterion.criterion (form h)).mpr ⟨.inl rfl,projection_closed (two h p)⟩

end FrontierResearch.SingleInside

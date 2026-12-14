import FrontierResearch.SingleCriterion

/-! Work with U a b z = b (a z) R[z]. The tree R is arbitrary.
A wrapper of even positive depth can always be lowered to depth two. -/
namespace FrontierResearch.SingleRear
open T SingleWire SingleLength
open SingleShape (Block dot)
open SingleRetract (eval degrees)
open SingleSeries (pad old_pad)
open SingleDepth (Has target)
open LastBlock (basis)

def form (r : Block) : SingleTail.Form := ⟨true,[],[],r,[]⟩
def rule (r : Block) := SingleTail.row (form r)
abbrev U (r : Block) := u (n := 1) (rule r)
abbrev W (r : Block) (a b : T 1) := U r ⬝ a ⬝ b
abbrev Known (r : Block) := Old (n := 0) (rule r)
abbrev Depth (r : Block) := Has (rule r) 0

variable {r : Block} {p q : T 1}

theorem act (r : Block) (a b x : T 1) :
    Conv (W r a b ⬝ x) (b ⬝ (a ⬝ x) ⬝ eval x r) :=
  zero (SingleTail.run (form r) a b x)

theorem known (a : Known r p) (b : Known r q) : Known r (W r p q) :=
  old_ap (old_ap (old_u _) a) b

theorem push (e : Conv p q) (x : T 1) : Conv (p ⬝ x) (q ⬝ x) := .ap e (.refl _)
theorem arg (x : T 1) (e : Conv p q) : Conv (x ⬝ p) (x ⬝ q) := .ap (.refl _) e
theorem extra (e : Added p i q) (x : T 1) : Added p (i+1) (q ⬝ x) := .push e (.refl _)

theorem closed (h : Depth r i) : Represents (basis (rule r)) (target i) := by
  obtain ⟨a,o,s⟩ := h
  have b := expose_u o (old_k _)
  have c := (act r a k (var none)).trans ((k_two _ _).trans (s _))
  obtain ⟨q,t,v⟩ := close_under b c
  have j := Last.closed (.tail _ (.head _)) t
  have e : (Last.shut : V 0 → T 0) = (fun i => var (id i)) := by funext i; cases i
  rw [e,sub_renaming,ren_id] at j
  exact ⟨_,j,v⟩

theorem done (h : Depth r 2) : Complete (basis (rule r)) :=
  (SingleCriterion.criterion (form r)).mpr ⟨.inl rfl,closed h⟩

theorem lower (h : Depth r (i+1+d)) (o : Known r q) (v : Increases q i) :
    Depth r d := by
  obtain ⟨p,hp,w⟩ := h
  exact ⟨_,known hp o,fun x => remove (i+1) d
    (before (extra (v (pad (i+1+d) x)) _) ((act _ _ _ _).trans (push (arg q (w x)) _)))⟩

def J (r : Block) := W r (U r) (U r ⬝ (k ⬝ k))

theorem send (r : Block) : Increases (J r) 1 := by
  intro x
  have e := (act r (U r) (U r ⬝ (k ⬝ k)) x).trans (act r _ _ _)
  have f := (push (arg (U r ⬝ x) (k_two (k : T 1) (eval x r))) (eval (eval x r) r)).trans
    (act r _ _ _)
  exact .push (.same (.refl x)) (e.trans (f.trans (k_two _ _)))

theorem down (h : Depth r (2*i+d)) : Depth r d := by
  induction i with
  | zero => rw [Nat.mul_zero,Nat.zero_add] at h; exact h
  | succ i ih =>
    rw [show 2*(i+1)+d = 2+(2*i+d) by omega] at h
    exact ih (lower h (known (old_u _) (old_ap (old_u _) (old_ap (old_k _) (old_k _)))) (send r))

theorem up (s : Depth r d) (t : Depth r 3) : Depth r (d+2) := by
  obtain ⟨p,hp,wp⟩ := s
  obtain ⟨q,hq,wq⟩ := t
  refine ⟨_,known hp hq,fun x => ?_⟩
  have e := (wq (p ⬝ x)).trans (SingleTail.pad_conv (wp x) 3)
  rw [← pad_add,show 3+d = 1+(d+2) by omega] at e
  exact remove 1 (d+2) (.push (.same e) (act r p q x))

theorem odd (t : Depth r 3) (i : Nat) : Depth r (2*i+1) := by
  induction i with
  | zero => exact ⟨_,old_k _,simple_k _⟩
  | succ i ih =>
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega]
    exact up ih t

def base (r : Block) := W r k (k ⬝ k)
def first (r : Block) := W r k (base r)

theorem base_old (r : Block) : Known r (base r) :=
  known (old_k _) (old_ap (old_k _) (old_k _))

theorem load (r : Block) (x : T 1) : Conv (base r ⬝ x) (k ⬝ eval x r) :=
  (act r _ _ _).trans (push (k_two _ _) _)

theorem spine (x : T 1) (r : Block) : Added x (degrees r) (eval x r) := by
  induction r with
  | leaf => exact .same (.refl _)
  | fork _ _ ih _ => exact extra ih _

theorem first_act (d : degrees r = i+1) : Increases (first r) i := by
  intro x
  have e := (act r k (base r) x).trans ((push (load _ _) _).trans (k_two _ _))
  have v := spine (k ⬝ x) r
  rw [d] at v
  obtain ⟨a,s⟩ := strip v
  exact before (SingleTail.shift (k_two x a) s) e

theorem odd_spine (t : Depth r 3) (e : degrees r = 2*i+1) : Depth r 2 := by
  have a := odd t (i+1)
  rw [show 2*(i+1)+1 = 2*i+1+2 by omega] at a
  exact lower a (known (old_k _) (base_old r)) (first_act e)

def box (r : Block) (a c : T 1) := W r (U r ⬝ (k ⬝ a)) (U r ⬝ (k ⬝ c))

theorem box_old (a : Known r p) (c : Known r q) : Known r (box r p q) :=
  known (old_ap (old_u _) (old_ap (old_k _) a)) (old_ap (old_u _) (old_ap (old_k _) c))

theorem unbox (r : Block) (a c x : T 1) :
    Conv (box r a c ⬝ x) (x ⬝ a ⬝ eval c r ⬝ eval (eval x r) r) := by
  have m : Conv (W r (k ⬝ a) x ⬝ c) (x ⬝ a ⬝ eval c r) :=
    (act _ _ _ _).trans (push (arg _ (k_two _ _)) _)
  exact (act _ _ _ _).trans ((act _ _ _ _).trans
    (push ((arg _ (k_two _ _)).trans m) _))

end FrontierResearch.SingleRear

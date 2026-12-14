import FrontierResearch.SingleLoop

/-! The projection supplies open exchange and composition with the
loop rule. Close by the uniform test, then finish the four-leaf census. -/
namespace FrontierResearch.SingleLoopBasis
open T SingleLoop SingleWire
open LastBlock (basis)
open SingleFour (loop)

variable {n : Nat}

def H (f g : T n) := v g (v f (P 16))

theorem compose (f g x : T n) : Conv (H f g ⬝ x) (f ⬝ (g ⬝ x)) := by
  have r := (act g (v f (P 16)) x).trans (push (act _ _ _) _)
  exact r.trans ((push (push (projection _) _) _).trans
    ((push (k_two _ _) _).trans (k_two _ _)))

def d3 : T n := H k (P 16)
def d5 : T n := H (P 16) d3

open SingleSeries (pad)

theorem three (x : T n) : Conv (d3 ⬝ x) (pad 3 x) :=
  (compose _ _ _).trans (arg k (projection _))

theorem five (x : T n) : Conv (d5 ⬝ x) (pad 5 x) :=
  (compose _ _ _).trans ((arg _ (three _)).trans (projection _))

theorem send (a y : T n) : Conv (v d3 (first a) ⬝ y) (y ⬝ first a) := by
  have p := push (arg (first a) (three y)) (first a)
  have v := push (first_act a (pad 3 y)) (first a)
  exact (act _ _ _).trans (p.trans (v.trans ((push (push (push (eat 2 y _) _) _) _).trans
    ((push (push (eat 1 y _) _) _).trans (push (eat 0 y _) _)))))

def wrap (a : T n) := H (v d3 (first a)) (H VU VU)
def L (a : T n) := v (wrap a) (VU ⬝ (k ⬝ d5))

theorem send2 (a x : T n) : Conv (wrap a ⬝ x) (v (VU ⬝ x) (first a)) :=
  (compose _ _ _).trans ((arg _ (compose _ _ _)).trans (send _ _))

theorem take5 (x a b c d e : T n) : Conv (d5 ⬝ x ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e) x :=
  (push (push (push (push (push (five x) a) b) c) d) e).trans
    ((push (push (push (push (eat 4 x _) _) _) _) _).trans
    ((push (push (push (eat 3 x _) _) _) _).trans ((push (push (eat 2 x _) _) _).trans
    ((push (eat 1 x _) _).trans (eat 0 x _)))))

theorem exchange (a x : T n) : Conv (L a ⬝ x) (x ⬝ a) := by
  let d := VU ⬝ (k ⬝ (d5 : T n))
  let w := v x d5
  let r := wrap a ⬝ x
  have eq : Conv (L a ⬝ x) (r ⬝ d5 ⬝ r) :=
    (act (wrap a) d x).trans ((act _ _ _).trans (push (arg r (k_two _ _)) _))
  have next : Conv (r ⬝ d5) (first a ⬝ w ⬝ first a) :=
    (push (send2 _ _) _).trans (act _ _ _)
  exact eq.trans ((push next _).trans ((push (push (first_act _ _) _) _).trans
    ((push (push (push (push (act x d5 a) _) _) _) _).trans (take5 _ _ _ _ _ _))))

variable {a b : T (n+1)}

theorem old_v (ha : Old loop a) (hb : Old loop b) : Old loop (v a b) :=
  old_ap (old_ap (old_u _) ha) hb

theorem old_tower (m : Nat) : Old loop (tower (n := n+1) m) := by
  induction m with
  | zero => exact old_k _
  | succ _ ih => exact old_ap (old_k _) ih

theorem old_first (ha : Old loop a) : Old loop (first a) :=
  old_v (old_ap (old_u _) (old_ap (old_k _) ha)) (old_ap (old_u _) (old_k _))

theorem old_second (ha : Old loop a) : Old loop (second a) :=
  old_v (old_u _) (old_ap (old_u _)
    (old_ap (old_k _) (old_ap (old_u _) (old_ap (old_k _) ha))))

theorem old_A (m : Nat) : Old loop (A (n := n+1) m) := by
  match m with
  | 0 | _+5 => exact old_first (old_tower _)
  | 1 => exact old_v (old_k _) (old_ap (old_u _) (old_k _))
  | 2 | 3 | 4 => exact old_second (old_tower _)

theorem old_frame (i : Nat) : Old loop (frame (n := n+1) i) := by
  unfold frame
  split
  · exact old_ap (old_u _) (old_A _)
  split
  · exact old_u _
  · exact old_k _

theorem old_P (m : Nat) : Old loop (P (n := n+1) m) := by
  induction m with
  | zero => exact old_k _
  | succ _ ih => exact old_v (old_frame _) ih

theorem old_H (ha : Old loop a) (hb : Old loop b) : Old loop (H a b) :=
  old_v hb (old_v ha (old_P _))

theorem old_L (ha : Old loop a) : Old loop (L a) := by
  have h3 : Old loop (d3 : T (n+1)) := old_H (old_k _) (old_P _)
  have h5 := old_H (old_P 16) h3
  exact old_v (old_H (old_v h3 (old_first ha)) (old_H (old_u _) (old_u _)))
    (old_ap (old_u _) (old_ap (old_k _) h5))

theorem complete : Complete (basis loop) := by
  have hf : Old loop Cancel.f := ⟨_,.name (d := 2) none,rfl⟩
  have hg : Old loop Cancel.g := ⟨_,.name (d := 2) (some none),rfl⟩
  obtain ⟨p,t,e⟩ := old_L hf
  obtain ⟨q,s,w⟩ := old_H hf hg
  apply (SingleUniform.two_tests loop).mpr
  constructor
  · exact ⟨_,t,by rw [e]; exact exchange _ _⟩
  · exact ⟨_,s,by rw [w]; exact compose _ _ _⟩

theorem earlier (h : SingleFour.early c) : Complete (basis c) ↔ c = loop :=
  ⟨SingleAll.earlier h,fun e => e.symm ▸ complete⟩

/-- All three choices of repeated argument under the closed β convention. -/
theorem classification (h : SingleAll.doubled c) :
    Complete (basis c) ↔ c = S.body ∨ c = LastBlock.shape true [] [] ∨ c = loop := by
  rw [SingleAll.reduce h]
  exact or_congr_right (or_congr_right ⟨And.left,fun h => ⟨h,complete⟩⟩)

theorem word_counts (c : TriadRows.Row) :
    (SingleShape.word c).length = SingleFour.count false c + SingleFour.count true c ∧
      (SingleShape.word c).count false = SingleFour.count false c := by
  induction c with
  | leaf i => match i with
    | none | some none | some (some none) => exact ⟨rfl,rfl⟩
  | fork _ _ a b =>
    simp only [SingleShape.word,List.length_append,List.count_append,SingleFour.count]
    exact ⟨by omega,by omega⟩

theorem once (ht : SingleFour.count false c = 1) (hb : SingleFour.count true c = 1) :
    SingleShape.once c := by
  obtain ⟨l,q⟩ := word_counts c
  rw [ht,hb] at l
  rw [ht] at q
  unfold SingleShape.once
  generalize SingleShape.word c = w at *
  match w with
  | [false,true] => exact ⟨false,rfl⟩
  | [true,false] => exact ⟨true,rfl⟩
  | [false,false] | [true,true] => contradiction
  | [] | [_] => cases l
  | _::_::_::_ => simp only [List.length_cons] at l; omega

/-- Direct occurrence-count version. Every binder is used. -/
theorem four_leaves (size : SingleFour.size c = 4)
    (ht : 1 ≤ SingleFour.count false c) (hb : 1 ≤ SingleFour.count true c)
    (hx : 1 ≤ SingleDecision.copies c) :
    Complete (basis c) ↔ c = S.body ∨ c = LastBlock.shape true [] [] ∨ c = loop := by
  rw [SingleFour.total] at size
  apply classification
  by_cases v : SingleDecision.copies c = 2
  · exact .inr ⟨once (by omega) (by omega),v⟩
  · refine .inl ⟨by omega,?_⟩
    by_cases w : SingleFour.count false c = 2
    · exact .inl ⟨w,by omega⟩
    · exact .inr ⟨by omega,by omega⟩

end FrontierResearch.SingleLoopBasis

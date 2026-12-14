import FrontierResearch.SingleRamp

/-! Factor the beginning and the end of the appended stack independently. The two decompositions will be used by the reset and the exit. -/
namespace FrontierResearch.SingleSchedule
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleLift SingleRamp SingleDeck

def F (s : Counts) (z : T 1) := state s (prog s) z
def S (s : Counts) (z : T 1) := frame s (dataList s) (prog s) z
def stack (s : Counts) (z : T 1) := blocks (S s z) (s.J+1) ++ copies (F s z) s.R

theorem openState (s : Counts) (z x : T 1) :
    Conv (G s (F s z) ⬝ x) (app x (stack s z)) := by
  have e : Writes (F s z) (S s z) := reach s _ _ _ (writes s)
  exact SingleGrid.pair s 0 e e x

theorem sizeS (s : Counts) (z : T 1) : (S s z).length = N s :=
  area _ _ _ (SingleRamp.span s)

theorem sizeAll (s : Counts) (z : T 1) : (stack s z).length = total s + s.R := by
  rw [stack,List.length_append,width,sizeS,size,total]

theorem many (s : Counts) : 2 ≤ M s := Nat.le_trans s.two (product s)

theorem square (s : Counts) : 1 ≤ s.J*s.J := Nat.mul_le_mul s.one s.one

theorem lead (s : Counts) : ∃ w e, blocks (slots s (c s) (a s)) s.J =
    (c s ⬝ w) :: (copies (c s) (M s) ++ a s :: a s :: e) ∧
    e.length = wide s - (M s + 3) := by
  have t := s.two
  have g := square s
  have u : ∃ w l, blocks (slots s (c s) (a s)) s.J =
      (c s ⬝ w) :: (copies (c s) (M s) ++ a s :: a s :: l) := by
    rw [beginBlock _ s.one]
    generalize blocks (slots s (c s) (a s)) (s.J-1) = r
    rw [slots,show s.J*s.J = s.J*s.J-1+1 by omega,SingleSeries.iter_succ,inner]
    simp only [List.cons_append,List.append_assoc]
    exact ⟨_,_,rfl⟩
  obtain ⟨w,l,q⟩ := u
  refine ⟨w,l,q,?_⟩
  have j := congrArg List.length q
  simp only [width,SingleLift.length,List.length_cons,List.length_append,size] at j
  unfold wide
  omega

theorem here (s : Counts) : ∃ w e d, dataList s =
    (c s ⬝ w) :: (copies (c s) (M s) ++ a s :: a s :: (e ++ p s :: b s :: d)) ∧
    e.length = wide s-3 := by
  obtain ⟨w,l,u,v⟩ := lead s
  have t := many s
  have r : ∃ t d, slots s (p s) (b s) = t ++ p s :: b s :: d ∧ t.length = M s := by
    rw [slots,show M s = M s-1+1 by omega,SingleList.final,SingleGrid.first]
    simp only [List.append_assoc]
    exact ⟨_ :: copies (p s) (M s-1),_,rfl,by rw [List.length_cons,size]⟩
  obtain ⟨x,d,e,f⟩ := r
  refine ⟨w,l++x,d++copies (H s (c s) (a s)) s.R,?_,?_⟩
  · rw [dataList,layout,u,e]
    simp only [List.cons_append,List.append_assoc]
  · have := bound s
    have hb : base s = M s + (s.R+s.R) := rfl
    have hr := s.two
    rw [List.length_append,f]
    omega

theorem outer (s : Counts) (z : T 1) : ∃ l, stack s z =
    dataList s ++ l ++ [F s z,F s z] := by
  rw [stack,front,ends]
  unfold S
  rw [frame,beginBlock _ (square s)]
  rw [← List.append_assoc, List.append_assoc (dataList s),List.append_assoc (dataList s),
    List.append_assoc (dataList s)]
  exact ⟨_,rfl⟩

theorem initial (s : Counts) (z : T 1) : ∃ w t, stack s z =
    (c s ⬝ w) :: c s :: c s :: t ∧ Win s (F s z) (c s :: c s :: t) := by
  obtain ⟨w,e,d,r,g⟩ := here s
  obtain ⟨l,q⟩ := outer s z
  rw [r] at q
  have p1 : (d ++ l).length = endSize s := by
    have j := sizeAll s z
    rw [q] at j
    simp only [List.length_append,List.length_cons,List.length_nil,size] at j
    have := bound s
    rw [List.length_append,endSize]
    omega
  have u := win s (F s z) e (d ++ l) g p1
  rw [both _ (many s)] at u q
  unfold tail at u
  simp only [List.cons_append,List.append_assoc] at u q
  exact ⟨_,_,q,u⟩

theorem lastRun (s : Counts) (z : T 1) :
    ∃ l, stack s z = l ++ (copies z s.R ++ copies (prog s) (M s-1) ++ copies (F s z) s.R) ∧
      l.length + (M s-1) + s.R = total s := by
  have q : ∃ l, stack s z = l ++ (copies z s.R ++ copies (prog s) (M s-1) ++ copies (F s z) s.R) := by
    rw [stack,blocks]
    generalize blocks (S s z) s.J = b
    rw [S,frame,← List.singleton_append,List.append_assoc b]
    simp only [List.append_assoc]
    rw [← List.append_assoc b,← List.append_assoc (b ++ _)]
    exact ⟨_,rfl⟩
  obtain ⟨l,u⟩ := q
  refine ⟨_,u,?_⟩
  have v := sizeAll s z
  rw [u] at v
  simp only [List.length_append,size] at v
  omega

theorem resetK (s : Counts) (z : T 1) : Conv (G s (F s z) ⬝ k) (G s (F s z)) := by
  obtain ⟨w,t,e,h⟩ := initial s z
  have q := openState s z k
  rw [e] at q
  have r := sizeAll s z
  rw [e] at r
  simp only [List.length_cons] at r
  have b := bound s
  have m : s.R ≤ M s := product s
  have v := h (s.R+1) (by omega) (P s)
  rw [List.drop_succ_cons] at v
  refine q.trans ((lift (k_two (c s ⬝ w) (c s)) (c s :: t)).trans ?_)
  have u := discard (d := s.R+1) (U s 0 ⬝ P s) (w :: c s :: t)
    (by simp only [List.length_cons]; omega)
  rw [List.drop_succ_cons] at u
  exact u.trans v

theorem resetU (s : Counts) (z : T 1) :
    Conv (G s (F s z) ⬝ U s 0) (G s (F s z)) := by
  obtain ⟨w,t,e,h⟩ := initial s z
  have q := openState s z (U s 0)
  rw [e] at q
  have b := many s
  exact q.trans ((peel s (c s ⬝ w) (c s) (U s 0 ⬝ P s) t).trans (h 2 (by omega) (P s)))

def extra (s : Counts) (z : T 1) :=
  iter (P s) (c s) s.J :: (copies (P s) s.R ++ (stack s z).drop 3)

theorem enter (s : Counts) (z d : T 1) :
    Conv (G s (F s z) ⬝ (U s 0 ⬝ d)) (app d (extra s z)) := by
  obtain ⟨w,t,e,_⟩ := initial s z
  have q := openState s z (U s 0 ⬝ d)
  rw [e] at q
  rw [extra,e]
  refine q.trans ((hop s d (c s ⬝ w) (c s) (c s :: t)).trans ?_)
  rw [SingleGrid.final,List.append_assoc]
  have i : (w :: iter d (c s) s.J :: copies d (s.R-1)).length = s.R+1 := by
    rw [List.length_cons,List.length_cons,size,back]
  have u := skip (U s 0 ⬝ P s) i (d :: c s :: t)
  exact u.trans (hop s (P s) d (c s) t)

theorem sizeExtra (s : Counts) (z : T 1) :
    (extra s z).length = total s + 2*s.R - 2 := by
  have := bound s
  rw [extra,List.length_cons,List.length_append,size,List.length_drop,sizeAll]
  omega

theorem resetV (s : Counts) (z : T 1) :
    Conv (G s (F s z) ⬝ (U s 0 ⬝ prog s)) (G s (F s z)) := by
  obtain ⟨l,q⟩ := outer s z
  have j := sizeAll s z
  have v := s.two
  have b := bound s
  rw [q,List.length_append,List.length_append,List.length_cons,List.length_cons,
    List.length_nil] at j
  have o : 1 ≤ s.J := s.one
  have x := enter s z (prog s)
  rw [extra,q,List.drop_append_of_le_length (by rw [List.length_append]; omega),app] at x
  rw [show s.J = s.J-1+1 by omega,SingleSeries.iter_succ] at x
  refine x.trans ((lift (writes s _) _).trans ?_)
  rw [← append,← List.append_assoc (copies _ _),← List.append_assoc]
  refine pairEnd (p := U s 0) (d := deep s) (l := iter (P s) (c s) (s.J-1) ::
    (dataList s ++ (copies (P s) s.R ++ (dataList s ++ l).drop 3))) (F s z) ?_
  rw [List.length_cons,List.length_append,SingleRamp.span,List.length_append,size,List.length_drop,
    List.length_append,deep]
  omega

def select (s : Counts) (x : T 1) : Nat → T 1
  | 0 => pad (s.R-1) x
  | i+1 => pad s.R (U s 0 ⬝ (k ⬝ select s x i))

theorem known (s : Counts) {x : T 1} (o : Known s 0 x) (i : Nat) :
    Known s 0 (select s x i) := by
  induction i with
  | zero => exact SingleSeries.old_pad _ o
  | succ _ ih => exact SingleSeries.old_pad _ (old_ap (old_u _) (old_ap (old_k _) ih))

theorem resetB (s : Counts) (z : T 1) (n : Nat) :
    Conv (G s (F s z) ⬝ (k ⬝ select s (U s 0) n)) (G s (F s z)) := by
  obtain ⟨w,t,e,h⟩ := initial s z
  have q := openState s z (k ⬝ select s (U s 0) n)
  rw [e,app] at q
  refine q.trans ((lift (k_two _ (c s ⬝ w)) _).trans ?_)
  have r := sizeAll s z
  rw [e,List.length_cons] at r
  have b := bound s
  have m : s.R ≤ M s := product s
  cases n with
  | zero =>
    refine (discard (d := s.R-1) (U s 0) _ (by omega)).trans ?_
    obtain ⟨u,l,a⟩ := nonempty (l := (c s :: c s :: t).drop (s.R-1))
      (by rw [List.length_drop]; omega)
    have j := h s.R (by omega) u
    have d : (c s :: c s :: t).drop s.R = l := by
      rw [← back s,← List.drop_drop,a]
      rfl
    rw [a]
    rw [d] at j
    exact j
  | succ i =>
    exact (discard (d := s.R) _ _ (by omega)).trans (h s.R (by omega) _)

end FrontierResearch.SingleSchedule

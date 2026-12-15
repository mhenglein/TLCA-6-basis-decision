import FrontierResearch.SingleLinked1215Universe

/-! A length recurrence for the exact finite input list. This avoids
a quadratic duplicate check and uses no evaluation of candidate programs. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open LastBlock (basis)
open TriadRows (Row)
open SingleShape (word once)
open SingleDecision (copies)

def volume : Nat → List Bool → Nat → Nat
  | 0,_,_ => 0
  | n+1,w,d =>
    if w.length+d≤n+1 then
      (tips w d).length + ((cuts w d).map fun c =>
        volume n (w.take c.1) c.2 * volume n (w.drop c.1) (d-c.2)).sum
    else 0

theorem forksLength (xs ys : List Row) :
    (forks xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [forks]
  | cons x xs ih =>
    unfold forks at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem volumeCorrect (n : Nat) (w : List Bool) (d : Nat) :
    (pool n w d).length = volume n w d := by
  induction n generalizing w d with
  | zero => rfl
  | succ n ih =>
    rw [pool,volume]
    split
    · simp only [List.length_append,List.length_flatMap,forksLength,ih]
    rfl

def allFour := pool 6 [true,false] 4 ++ pool 6 [false,true] 4

theorem allFourUnique : allFour.Nodup := by
  apply List.nodup_append.mpr
  refine ⟨universeUnique _ _ _,universeUnique _ _ _,?_⟩
  intro a h b u eq
  subst b
  have w := (universeSound h).1.symm.trans (universeSound u).1
  contradiction

theorem allFourCover {c : Row} : c ∈ allFour ↔ once c ∧ copies c=4 := by
  rw [allFour,List.mem_append]
  constructor
  · rintro (h|h)
    · exact ⟨⟨true,(universeSound h).1⟩,(universeSound h).2⟩
    exact ⟨⟨false,(universeSound h).1⟩,(universeSound h).2⟩
  rintro ⟨⟨i,h⟩,d⟩
  have u := universeComplete (c:=c) (n:=6) (by rw [h,d];exact Nat.le_refl _)
  rw [h,d] at u
  cases i
  · exact .inr u
  exact .inl u

/-- Only fifteen entries. The recurrence below checks every one. -/
def amounts : Nat → Nat → Nat
  | 0,d => [0,1,1,2,5][d]?.getD 0
  | 1,d => [1,2,6,20,70][d]?.getD 0
  | 2,d => [1,6,30,140,630][d]?.getD 0
  | _,_ => 0

def updateSum (a d : Nat) : Nat :=
  (if a+d=1 then 1 else 0) +
    (((List.range (a+1)).flatMap fun i => (List.range (d+1)).map (Prod.mk i)).map
      fun c => amounts c.1 c.2 * amounts (a-c.1) (d-c.2)).sum

theorem checkedTable (a d : Nat) (lo : a≤2) (hi : d≤4) :
    updateSum a d = amounts a d := by
  have m : a=0 ∨ a=1 ∨ a=2 := by omega
  have l : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
  rcases m with rfl|rfl|rfl <;> rcases l with rfl|rfl|rfl|rfl|rfl <;> decide

theorem countTips (w : List Bool) (d : Nat) :
    (tips w d).length = if w.length + d = 1 then 1 else 0 := by
  match w,d with
  | [],0 | [],1 | [_],0 => rfl
  | [],_+2 | [_],_+1 | _::_::_,_ =>
    rw [if_neg (by simp only [List.length_cons,List.length_nil];omega)]
    rfl

theorem sizeFromTable (n : Nat) (w : List Bool) (d : Nat)
    (lo : w.length≤2) (hi : d≤4) (le : w.length+d≤n) :
    volume n w d = amounts w.length d := by
  induction n generalizing w d with
  | zero =>
    rw [show w.length=0 by omega,show d=0 by omega]
    rfl
  | succ n ih =>
    rw [volume,if_pos le,countTips,← checkedTable _ _ lo hi]
    unfold updateSum
    apply congrArg (fun t => (if w.length+d=1 then 1 else 0)+t)
    apply congrArg List.sum
    apply List.map_inj_left.mpr
    rintro ⟨i,j⟩ h
    obtain ⟨a,b⟩ := fitsCut.mp h
    simp only
    have left : (w.take i).length=i := by rw [List.length_take,Nat.min_eq_left a]
    have right : (w.drop i).length=w.length-i := List.length_drop
    by_cases zero : i+j=0
    · have := ih (w.take i) j (by omega) (by omega) (by omega)
      rw [this,left,show i=0 by omega,show j=0 by omega]
      simp only [show amounts 0 0=0 from rfl,Nat.zero_mul]
    by_cases last : (w.length-i)+(d-j)=0
    · have := ih (w.drop i) (d-j) (by omega) (by omega) (by omega)
      rw [this,right,show w.length-i=0 by omega,show d-j=0 by omega]
      simp only [show amounts 0 0=0 from rfl,Nat.mul_zero]
    rw [ih (w.take i) j (by omega) (by omega) (by omega),
      ih (w.drop i) (d-j) (by omega) (by omega) (by omega),left,right]

theorem allFourLength : allFour.length=1260 := by
  rw [allFour,List.length_append,volumeCorrect,volumeCorrect,
    sizeFromTable _ _ _ (by decide) (by decide) (by decide),
    sizeFromTable _ _ _ (by decide) (by decide) (by decide)]
  rfl


def negativeFour := allFour.filter (fun c => !acceptsFour c)

/-- Move each head to the front. The library's general counting
characterisation of permutations uses classical decidability. -/
theorem matchRows {xs ys : List Row} (p : xs.Nodup) (q : ys.Nodup)
    (eq : ∀ c, c ∈ xs ↔ c ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons b bs => exact False.elim (List.not_mem_nil ((eq b).mpr (.head _)))
  | cons a xs ih =>
    obtain ⟨s,t,rfl⟩ := List.append_of_mem ((eq a).mp (.head _))
    have perm : (s ++ a :: t).Perm (a :: (s ++ t)) := List.perm_middle
    obtain ⟨ha,hx⟩ := List.nodup_cons.mp p
    obtain ⟨hb,hy⟩ := List.nodup_cons.mp (perm.nodup_iff.mp q)
    refine (List.Perm.cons a (ih hx hy ?_)).trans perm.symm
    intro c
    have same := (eq c).trans perm.mem_iff
    constructor
    · intro h
      rcases List.mem_cons.mp (same.mp (.tail _ h)) with rfl | u
      · exact False.elim (ha h)
      exact u
    intro h
    rcases List.mem_cons.mp (same.mpr (.tail _ h)) with rfl | u
    · exact False.elim (hb h)
    exact u

theorem positiveRows : (allFour.filter acceptsFour).Perm fourList := by
  have pos : (allFour.filter acceptsFour).Nodup := List.Pairwise.filter _ allFourUnique
  apply matchRows pos listCount.2
  intro c
  rw [List.mem_filter,allFourCover,listedExactly]
  constructor
  · rintro ⟨⟨o,h⟩,v⟩
    exact ⟨o,h,(decideFour o h).mp v⟩
  rintro ⟨o,h,v⟩
  exact ⟨⟨o,h⟩,(decideFour o h).mpr v⟩

theorem negativeRows {c : Row} :
    c ∈ negativeFour ↔ once c ∧ copies c=4 ∧ ¬Complete (basis c) := by
  rw [negativeFour,List.mem_filter,allFourCover]
  constructor
  · rintro ⟨⟨o,h⟩,v⟩
    refine ⟨o,h,fun yes => ?_⟩
    rw [(decideFour o h).mpr yes] at v
    contradiction
  rintro ⟨o,h,v⟩
  have no : acceptsFour c ≠ true := fun yes => v ((decideFour o h).mp yes)
  exact ⟨⟨o,h⟩,by simp [no]⟩

theorem fourCounts : allFour.Nodup ∧ allFour.length=1260 ∧
    fourList.Nodup ∧ fourList.length=22 ∧ negativeFour.Nodup ∧ negativeFour.length=1238 := by
  have pos := positiveRows.length_eq.trans listCount.1
  have total := (List.filter_append_perm acceptsFour allFour).length_eq.trans allFourLength
  rw [List.length_append,pos] at total
  refine ⟨allFourUnique,allFourLength,listCount.2,listCount.1,
    List.Pairwise.filter _ allFourUnique,?_⟩
  unfold negativeFour
  omega

end FrontierResearch.SingleLinked1215

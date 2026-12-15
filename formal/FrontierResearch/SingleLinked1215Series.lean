import FrontierResearch.SingleLinked1215Return

/-! A neutral pass by a live operator preserves consecutive peaks on a unary input. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


/-- A series of exactly k peaks. The terminal activation is required
but its cost is not counted in n. -/
inductive Series : Nat → Raw → List Raw → Nat → Prop
  | stop {p : Raw} {e : List Raw} {m : Nat} : On rule p e m → Series 0 p e 0
  | next {v p : Raw} {e s : List Raw} {i j k : Nat} : Peak v p e s i → Series k v s j → Series (k+1) p e (i+j)

theorem seriesOn (h : Series k p e n) : ∃ m, On rule p e m := by
  induction h with
  | stop a => exact ⟨_,a⟩
  | next g _ ih =>
    obtain ⟨_,a⟩ := ih
    exact ⟨_,summit g a⟩

theorem seriesTier (h : Series (k+1) p e n) : Tier p e n := by
  cases h with
  | next g h =>
    obtain ⟨_,a⟩ := seriesOn h
    exact ⟨_,_,_,_,by omega,g,a⟩

theorem seriesStep (d : Step rule p q) (h : Series (k+1) q e n) :
    Series (k+1) p e (n+1) := by
  cases h with
  | next g v =>
    rw [Nat.add_right_comm]
    exact .next (.step d g) v

theorem seriesDrop (no : ¬Earn N) (free : ¬Encounter N) (le : n≤N)
    (h : Series (k+2) p (z::e) n) : Series (k+1) (p ⋄ z) e n := by
  cases h with
  | next g v =>
    cases v with
    | next h u =>
      obtain ⟨_,a⟩ := seriesOn u
      rw [← Nat.add_assoc]
      exact .next ((peaks no free).2 (by omega) g h a) u

theorem seriesBand (h : Band t r v l s j) (tail : Series k t r n) :
    Series (k+l.length+1) v s (j+n) := by
  induction h with
  | one g => exact .next g tail
  | add g _ _ ih =>
    rw [Nat.add_assoc _ _ n,List.length_cons,Nat.add_succ k]
    exact .next g ih

theorem noLiveBefore (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j+k<N) (h : Pass rule p y e s i) (hi : e.length=s.length+1)
    (v : Pending t r l y s j) (tail : Tier t r k) : ¬Live rule p := by
  obtain ⟨_,act⟩ := pendingOn v
  intro live
  apply level no free h (by omega) live hi act
  rintro ⟨_,_,_,lt,w⟩
  exact noExtended no free ⟨_,_,_,_,_,_,_,_,_,by omega,w,v,tail⟩


theorem stretch (no : ¬Earn N) (free : ¬Encounter N)
    (le : i+j+k<N) (u : Pass rule p v e s i) (len : e.length=s.length)
    (g : Band t r v l s j) (tail : Series 1 t r k) (live : Live rule p) :
    Series (l.length+2) (p ⋄ v) e (i+j+k) := by
  induction i using Nat.strongRecOn generalizing p v e s l j with
  | ind i ih =>
    obtain ⟨_,d⟩ := seriesOn tail
    have act := bandOn g d
    cases casesPass u with
    | step a f =>
      obtain ⟨_,_,b⟩ := live
      obtain ⟨_,_,c⟩ := take a b
      rw [Nat.add_right_comm _ 1 j,Nat.add_right_comm _ 1 k]
      exact seriesStep (.left a) (ih _ (by omega) (by omega) f len g ⟨_,_,c⟩)
    | k => exact (noK live).elim
    | u => exact (noU live).elim
    | one => apply False.elim;simp only [List.length_cons] at len;omega
    | @inner c b _ _ mid _ n' k' f h =>
      have a := (upper no (by omega) f (.right h act)).1
      have z := (upper no (by omega) h act).1
      rw [List.length_cons] at a
      rw [Nat.add_right_comm (n'+k') 1 j,Nat.add_right_comm _ 1 k]
      apply seriesStep fire
      apply seriesDrop no free (by omega)
      by_cases hi : mid.length=s.length+1
      · have b' := (peaks no free).1 (by omega) h act hi
        have model := bandCanon no free (by omega) h hi g d
        obtain ⟨_,_,_,_,bound,w,a'⟩ := bandPeak g d
        have dead := plainDead (plainOnPeak no free (by omega) h hi w a')
        have y := ih _ (by omega) (by omega) f (by rw [List.length_cons];omega)
          (.add b' (modeled model) g) ((livePair live).resolve_left dead)
        rw [Nat.add_assoc n' k' j]
        exact y
      have perm := Pending.neutral h (by omega) g d
      have hi' : (R v::e).length=mid.length+1 := by rw [List.length_cons];omega
      have dead := noLiveBefore no free (by omega) f hi' perm (seriesTier tail)
      have peak := (peaks no free).1 (by omega) f (.right h act) hi'
      have y := ih _ (by omega) (by omega) h (by omega) g ((livePair live).resolve_right dead)
      rw [Nat.add_assoc n' k' j,Nat.add_assoc n' _ k]
      exact .next peak y
    | @endBlock c b _ _ mid _ d' k' f w =>
      have high := (upper no (by omega) f (along w act)).1
      have low := walkUpper no (by omega) w act
      obtain ⟨_,un,_⟩ := bandUnary g
      have ne : mid.length ≠ s.length := fun h => unaryNoWalk ⟨_,_,w,h⟩ act un
      obtain ⟨rfl,rfl⟩ := tripleLeft un w (by omega)
      rw [List.length_cons] at len
      have top := (peaks no free).1 (by omega) f (.left act) (by omega)
      have seq := seriesBand g tail
      rw [Nat.add_comm 1] at seq
      have h := seriesDrop no free (by omega) seq
      rw [Nat.add_zero,Nat.add_right_comm _ 1 j,Nat.add_right_comm _ 1 k,Nat.add_assoc d' j k]
      exact seriesStep fire (.next top h)

end FrontierResearch.SingleLinked1215

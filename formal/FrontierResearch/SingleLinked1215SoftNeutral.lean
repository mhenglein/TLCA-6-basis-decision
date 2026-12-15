import FrontierResearch.SingleLinked1215SoftBare

/-! Neutrality at the point where the first slot takes one unit.
The induction counts just the pass and its band. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


theorem softNeutral (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (le : n+(i+j)+k<N) (u : Pass rule p v (l++w::e) s i) (eq : (l++w::e).length=s.length)
    (g : Band t r v l s j) (d : On rule t r m)
    (cycle : Kite w) (dead : ¬Live rule (R t)) (stop : NoMeet t r k N)
    (src : Feed2 (stack (p ⋄ v) l ⋄ w) e n) : False := by
  generalize cost : i+j=b'
  induction b' using Nat.strongRecOn generalizing p v w e r s l i j m n with
  | ind b' ih =>
    have next : SoftInduction t k N b' := by
      intro p v w l e s r i j m n b le f eq g d cycle stop src
      exact ih _ b le f eq g d cycle stop src rfl
    subst b'
    have orig := u
    generalize shape : l++w::e=ls at u
    cases casesPass u with
    | step a f =>
      subst ls
      have st := Step.left (stack_step (.left a (r:=v)) l) (r:=w)
      exact next (by omega) (by omega) f eq g d cycle stop (feedStep2 src st)
    | k | one =>
      rw [shape] at eq
      simp only [List.length_cons] at eq
      omega
    | u => exact softBare no free quiet le next orig eq g d cycle dead stop src
    | @inner c b _ _ mid _ n' k' f h =>
      subst ls
      have act := bandOn g d
      have a := (upper no (by omega) f (.right h act)).1
      have z := (upper no (by omega) h act).1
      rw [List.length_cons] at a
      have st := Step.left (stack_step (fire (a:=c) (b:=b) (t:=v)) l) (r:=w)
      have start := feedStep2 src st
      by_cases hi : mid.length=s.length+1
      · have b' := (peaks no free).1 (by omega) h act hi
        have model := bandCanon no free (by omega) h hi g d
        exact next (l:=R v::l) (by omega) (by omega) f
          (by simp only [List.cons_append,List.length_cons];omega)
          (.add b' (modeled model) g) d cycle stop start
      have perm := Pending.neutral h (by omega) g d
      have peak := (peaks no free).1 (by omega) f (.right h act)
        (by rw [List.length_cons];omega)
      obtain ⟨_,eq',fold⟩ := softPrefix no free stop (by omega) peak perm cycle
      rw [eq'] at h
      exact next (by omega) (by omega) h (eq' ▸ show mid.length=s.length by omega)
        g d cycle stop (deliver2 fold start)
    | @endBlock c b _ _ _ _ _ _ f h =>
      subst ls
      have st := Step.left (stack_step (fire (a:=c) (b:=b) (t:=v)) l) (r:=w)
      exact softEnd no free quiet (by omega) f h eq g (tailItself l) d cycle dead
        (feedStep2 src st)

end FrontierResearch.SingleLinked1215

import FrontierResearch.SingleTimeWalk

/-! A second whole-body test, using the strict activation comparison. -/
namespace FrontierResearch.SingleTimeTest
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleTimeBase

open SingleTimeBound (Bound IH)
open SingleTimeWalk (gain time tight loose)
open SingleShadowTest (free)

def test (c : Row) : Bool :=
  loose SingleFollow.fst c [] false (-2) && loose SingleFollow.snd c [] false (-1) &&
    tight c [] 0

theorem next (h : test c) (ih : IH c N) (v : Pass c p t e r N) (act : On c t r m) :
    Bound c p t e r := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true] at h
  cases v with
  | step s w =>
    obtain ⟨a,b⟩ := ih w act (by omega)
    refine ⟨SingleShadowBase.backwards (.more (.left s) .done) a,fun e => ?_⟩
    rcases b e with d|l
    · exact .inl (no_move s d)
    exact .inr (before (.left s) (weaken l))
  | k => exact ⟨⟨Nat.le_refl _,fun _ => ⟨⟨_,.done⟩, fun _ => .done⟩⟩,fun _ => .inl noK⟩
  | u w =>
    have m := (gain ih (free _ _ _ _) w act (by omega) h.1.1).1
    simp only [Bound,SingleShadowBase.Limit,List.length_cons]
    exact ⟨⟨by omega,by intro _;exfalso;omega⟩,fun _ => .inl noU⟩
  | one w =>
    have m := (gain ih (free _ _ _ _) w act (by omega) h.1.2).1
    simp only [Bound,SingleShadowBase.Limit,List.length_cons]
    exact ⟨⟨by omega,by intro _;exfalso;omega⟩,by intro _;exfalso;omega⟩
  | two w =>
    obtain ⟨u,g⟩ := time ih (free _ _ _ _) w act (by omega) h.2
    exact ⟨SingleShadowBase.backwards (.more .u .done) u,fun e => .inr (before .u (g e))⟩

theorem all (h : test c) (v : Pass c p t e r n) (act : On c t r m) :
    Bound c p t e r := by
  induction n using Nat.strongRecOn generalizing p t e r m with
  | ind n ih => exact next h (fun w a s => ih _ s w a) v act

theorem exclude (h : test c) : ¬ Complete (LastBlock.basis c) := by
  intro m
  obtain ⟨_,_,_,v⟩ := obstruction m
  exact Nat.not_succ_le_self _ (all h v (.hit rfl)).1.1

end FrontierResearch.SingleTimeTest

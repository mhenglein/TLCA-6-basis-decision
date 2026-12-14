import FrontierResearch.SingleShadowSound

/-! A uniform obstruction from selected paths. No occurrence restrictions. -/
namespace FrontierResearch.SingleShadowTest
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleShadowBase

open SingleShadowAsk SingleShadowSound

/-- Sufficient for failure of completeness, for any ternary body. -/
def test (c : Row) : Bool :=
  ask SingleFollow.fst c [] (.loose false (-2)) && ask SingleFollow.snd c [] (.loose false (-1)) &&
    ask thd c [] (.tight 0)

theorem free (c : Row) (a b z : Raw) : reserved c a b z [] := by
  intro q m
  cases m

theorem next (h : test c) (ih : Shorter c N) (v : Pass c p t e r N) :
    Limit c (p ⋄ t) t e r 1 := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true] at h
  cases v with
  | step s w => exact backwards (.more (.left s) .done) (ih w (by omega))
  | k => exact ⟨Nat.le_refl _,fun _ => ⟨⟨_,.done⟩, fun _ => .done⟩⟩
  | u w =>
    have m := (sound ih (free _ _ _ _) w (by omega) h.1.1).1
    simp only [Limit,List.length_cons]
    exact ⟨by omega,by intro _;exfalso;omega⟩
  | one w =>
    have m := (sound ih (free _ _ _ _) w (by omega) h.1.2).1
    simp only [Limit,List.length_cons]
    exact ⟨by omega,by intro _;exfalso;omega⟩
  | two w => exact backwards (.more .u .done) (sound ih (free _ _ _ _) w (by omega) h.2)

theorem all (h : test c) (v : Pass c p t e r n) : Limit c (p ⋄ t) t e r 1 := by
  induction n using Nat.strongRecOn generalizing p t e r with
  | ind n ih => exact next h (fun w s => ih _ s w) v

theorem exclude (h : test c) : ¬ Complete (LastBlock.basis c) := by
  intro m
  obtain ⟨_,_,_,v⟩ := obstruction m
  exact Nat.not_succ_le_self _ (all h v).1

end FrontierResearch.SingleShadowTest

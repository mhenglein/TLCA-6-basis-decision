import FrontierResearch.SingleCycleBody

/-! A clock criterion for bodies ending in the same block twice. -/
namespace FrontierResearch.SingleCycleTest
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleTimeBase
open SingleFollowHead (headK excludes obstruction)
open TriadRows (kr gr hole)
open LastBlock (last basis)
open SingleShape (Block dot)
open SingleShadowBase (same equal)
variable {c d x y : Row} {a b p t z q : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {w : Block} {v : V 3} {D : Int} {cut : Row → Bool}
open SingleCycleBase

open SingleCyclePrice SingleCycleBody
open SingleShadowTest (free)

def test (w : Block) (d : Row) :=
  price noneOf SingleFollow.fst (body d w) [] (-2) &&
  price noneOf SingleFollow.snd (body d w) [] (-2) &&
  fine w && prefixOK w d

theorem next (ok : test w d) (h : IH (body d w) w N)
    (v : Pass (body d w) p t e r N) (a : On (body d w) t r m) :
    Bound (body d w) w p t e r := by
  rw [test,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  cases v with
  | step s u =>
    obtain ⟨g,l,w'⟩ := h u a (by omega)
    refine ⟨g,fun e => ?_,fun e => ?_⟩
    · exact (l e).imp (no_move s) (fun v => before (.left s) (weaken v))
    obtain ⟨k,f⟩ := w' e
    exact ⟨SingleShadowBase.early (.more (.left s) .done) k,fun y z => no_move s (f y z)⟩
  | k => exact ⟨Nat.le_refl _,fun _ => .inl noK,fun _ => ⟨⟨_,.done⟩,fun _ _ => noK⟩⟩
  | u s =>
    have z := gain h empty (free _ _ _ _) s a (by omega) ok.1.1.1
    simp only [Bound,List.length_cons]
    exact ⟨by omega,fun _ => .inl noU,fun _ => by exfalso;omega⟩
  | one s =>
    have z := gain h empty (free _ _ _ _) s a (by omega) ok.1.1.2
    simp only [Bound,List.length_cons]
    exact ⟨by omega,fun _ => by exfalso;omega,fun _ => by exfalso;omega⟩
  | two s => exact whole h ok.1.2 ok.2 .u s a (by omega)

theorem bound (ok : test w d)
    (v : Pass (body d w) p t e r n) (a : On (body d w) t r m) :
    Bound (body d w) w p t e r := by
  induction n using Nat.strongRecOn generalizing p t e r m with
  | ind n ih => exact next ok (fun g z l => ih _ l g z) v a

theorem exclude (ok : test w d) : ¬ Complete (basis (body d w)) := by
  intro yes
  obtain ⟨_,_,_,v⟩ := obstruction yes
  exact Nat.not_succ_le_self _ (bound ok v (.hit rfl)).1

end FrontierResearch.SingleCycleTest

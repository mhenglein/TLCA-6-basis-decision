import FrontierResearch.SingleSoloJoin

/-! Each self pass costs at least zero. At the last pair a layered input loses one. -/
namespace FrontierResearch.SingleSoloWalk
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open SingleShadowSquare (node square)
open TriadRows (gr kr hole)
variable {H h n i j k m : Nat} {a b p q t x y z : Raw} {e s r : List Raw}
open SingleSoloForm

open SingleSoloLayer SingleSoloJoin

theorem weakWalk (b₀ : Basic H n) (m₀ : i < n)
    (v : Walk (rule H) a b t (node h) thd e r i) (w : On (rule H) t r k) :
    e.length ≤ r.length := by
  induction h generalizing i e with
  | zero =>
    change Walk _ _ _ _ (.leaf thd) _ _ _ _ at v
    cases v
    exact Nat.le_refl _
  | succ h ih =>
    change Walk _ _ _ _ (.fork (node h) (node h)) _ _ _ _ at v
    cases v with
    | left g =>
      have le := ih m₀ g
      rw [List.length_cons] at le
      omega
    | right p g =>
      have le := self b₀ (by omega) p (along g w)
      exact Nat.le_trans le (ih (by omega) g)

theorem strictWalk (b₀ : Basic H n) (s₀ : Strict H n) (m₀ : i < n)
    (v : Walk (rule H) a b t (node (h+1)) thd e r i)
    (w : On (rule H) t r k) (l : Layer H t) : e.length < r.length := by
  induction h generalizing i e with
  | zero =>
    change Walk _ _ _ _ (.fork hole hole) _ _ _ _ at v
    cases v with
    | left g => cases g;rw [List.length_cons];omega
    | right p g => cases g;exact strict_self s₀ (by omega) p w l
  | succ h ih =>
    change Walk _ _ _ _ (.fork (node (h+1)) (node (h+1))) _ _ _ _ at v
    cases v with
    | left g =>
      have le := weakWalk b₀ m₀ g w
      rw [List.length_cons] at le
      omega
    | right p g =>
      have le := self b₀ (by omega) p (along g w)
      exact Nat.lt_of_le_of_lt le (ih (by omega) g)

theorem resume (v : Walk (rule H) a b t (node (h+1)) thd e r i)
    (w : On (rule H) t r k) : On (rule H) (R h t) e (i+k) := by
  rw [show R h t=run a b t (node (h+1)) from (read _ _ _ _).symm]
  exact along v w

end FrontierResearch.SingleSoloWalk

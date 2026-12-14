import FrontierResearch.SingleShadowAsk

/-! A passing path respects the bound computed for its selected slot. -/
namespace FrontierResearch.SingleShadowSound
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleShadowBase

open SingleShadowAsk

variable {mode : Query} {R : Query → Bool} {mark seen lit : Bool}

theorem goRight (u : Limit c (p ⋄ z) z e s 1)
    (price : e.length ≤ s.length + (if mark then 0 else 1))
    (hs : seen → ¬headK c t) (litEq : lit → z=t ∧ s=r)
    (ih : ∀ m, R m → answer c z t s r m)
    (g : onRight mark seen lit R mode) : answer c (p ⋄ z) t e r mode := by
  cases mode with
  | loose req d =>
    rw [onRight] at g
    obtain ⟨a,h⟩ := ih _ g
    refine ⟨by cases mark <;> simp at price a <;> omega,fun eq req t => ?_⟩
    have e : seen = false := by cases b : seen <;> first | rfl | exact (hs b t).elim
    apply h _ (by simp [req,e]) t
    cases mark <;> simp at price a ⊢ <;> omega
  | tight i =>
    simp only [onRight.eq_def] at g
    split at g
    · rename_i w
      rw [if_pos w] at price
      have h := (ih _ g).1
      exact ⟨by omega,by intro _;exfalso;omega⟩
    cases i with
    | succ j => exact SingleShadowBase.up u (ih (.tight j) g)
    | zero =>
      simp only [Bool.or_eq_true] at g
      rcases g with a|b
      · obtain ⟨rfl,rfl⟩ := litEq a
        exact u
      obtain ⟨h,b⟩ := ih _ b
      apply zero u (by omega)
      intro eq y
      cases x : seen with
      | true => exact hs x y
      | false => exact b (by omega) (by simp [x]) y

theorem sound (h : Shorter c N) (res : reserved c a b z f)
    (w : Walk c a b z d v e r n) (k : n<N)
    (ok : ask v d f mode) : answer c (run a b z d) (assign a b z v) e r mode := by
  induction d generalizing e n f mode with
  | leaf =>
    cases w
    simp [ask] at ok
    exact tip ok
  | fork x y ih jh =>
    rw [ask,Bool.and_eq_true] at ok
    cases w with
    | left t => exact goLeft (fun q => forbid (q:=.fork x y) res q) (fun _ m => ih res t k m) ok.1
    | right p t =>
      have rs := reserve res p
      exact goRight (lit:=same y (.leaf v)) (h p (by omega)) (cost h res p (by omega))
        (fun w => forbid (q:=.leaf v) rs w) (by intro v; cases equal v;cases t;exact ⟨rfl,rfl⟩)
        (fun _ m => jh rs t (by omega) m) ok.2

end FrontierResearch.SingleShadowSound

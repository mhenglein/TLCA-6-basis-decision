import FrontierResearch.SingleZeroAction

/-! At a final run of L's, first consume all positions contributed by the word through the last D. A single trigger then supplies one complete emitted list per final L. -/
namespace FrontierResearch.SingleZeroRun
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (emit)
open SingleBlankBase (Layers Scope Data eval)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (cost basic)
open SingleOneTail (base)
variable {v : Layers}
open SingleBlankTrigger (fire)
open SingleZeroList (start)
open SingleZeroCorrect (Undo)

def trail (w : Word) : Nat → Word
  | 0 => .D w
  | j+1 => .L (trail w j)

theorem split (w : Word) :
    (∃ n, w=SingleHot.power n) ∨ ∃ t j, w=trail t j := by
  induction w with
  | start => exact .inl ⟨0,rfl⟩
  | L w ih =>
    rcases ih with ⟨_,rfl⟩|⟨_,_,rfl⟩
    · exact .inl ⟨_+1,rfl⟩
    exact .inr ⟨_,_+1,rfl⟩
  | D w _ => exact .inr ⟨w,0,rfl⟩

theorem suffix (d : Data s) (e : s.w=.L w) : ∃ t j, s.w=trail t (j+1) := by
  rcases split w with ⟨i,h⟩|⟨t,j,h⟩
  · rw [h] at e
    exact (d.hasD (i+1) e).elim
  rw [h] at e
  exact ⟨_,_,e⟩

theorem supply {A : T 1 → T 1} (c : Scope s) (q : Undo A (cost w (R s)+1))
    (h : Writes a l) (i : Nat) (x z : T 1) :
    Conv (spell (U s ⬝ a) (A x) (trail w i) ⬝ z)
      (app (x ⬝ app z (blocks (emit a l s.w) i)) (copies a (i*R s))) := by
  induction i generalizing z with
  | zero =>
    rw [Nat.zero_mul]
    exact .ap (q (SingleBlankTrigger.trigger (basic c a) w _ _)) (.refl z)
  | succ i ih =>
    have g := fire c a (spell (U s ⬝ a) (A x) (trail w i)) z
    rw [← repeated] at g
    rw [Nat.succ_mul i (R s),SingleList.split,append,front,append]
    apply g.trans
    apply lift
    apply (ih _).trans
    exact lift (.ap (.refl _) (lift (SingleWordList.read h z s.w) _)) _

theorem layers (d : Data s) (e : s.w=.L w) :
    ∃ v : Option Layers, ∀ x : T 1, spell (U s) x s.w =
      U s ⬝ (match v with
        | none => base s d.a x
        | some v => eval s (base s d.a x) v) := by
  cases m : d.v with
  | seed => exact ⟨none,fun x => by rw [SingleBlankBase.writes d,m];rfl⟩
  | one v => exact ⟨some v,fun x => by rw [SingleBlankBase.writes d,m];rfl⟩
  | both v =>
    have r := d.word
    rw [m,SingleBlankBase.encode,e] at r
    contradiction

end FrontierResearch.SingleZeroRun

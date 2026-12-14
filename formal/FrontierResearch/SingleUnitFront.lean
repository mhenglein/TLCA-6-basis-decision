import FrontierResearch.SingleUnitFill

/-! The first D fixes the first two entries supplied by a partial U. The first entry uses one copy of the word expansion per initial L. -/
namespace FrontierResearch.SingleUnitFront
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (emit read)
open SingleSoleFire (fire)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case)
open SingleHot (power)

def Front (s : Spec) (w : Word) (i : Nat) (locked : Bool) :=
  ∀ {a l}, Writes a l → ∀ z, ∃ t : Terms, t.length+1=lefts w+rights w ∧
    ∀ x, Conv (spell (U s ⬝ a) x w ⬝ z)
      (app x (app (if locked then U s ⬝ a else z) (blocks (emit a l s.w) i) :: a :: t))

theorem grow (c : Case s) (h : Front s w (i+1) b) :
    Front s (.L w) (if b then i+1 else i+2) b := by
  intro a l v z
  obtain ⟨t,e,u⟩ := h v (spell a z s.w)
  refine ⟨t++[a],?_,fun x => ?_⟩
  · rw [List.length_append,List.length_cons,List.length_nil,lefts,rights];omega
  have g := (fire c.d a (spell (U s ⬝ a) x w) z).trans (SingleList.take (u x) [a])
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,List.cons_append] at g ⊢
    rw [SingleList.front _ (i+1),append]
    exact g.trans (lift (.ap (.refl _) (lift (read v z s.w) _)) _)
  exact g

theorem fix (h : Front s w (i+1) b) : Front s (.D w) (i+1) true := by
  intro a l v z
  obtain ⟨t,e,u⟩ := h v (U s ⬝ a)
  refine ⟨t++[z],?_,fun x => ?_⟩
  · rw [List.length_append,List.length_cons,List.length_nil,lefts,rights];omega
  cases b <;> exact SingleList.take (u x) [z]

theorem initial (c : Case s) (w : Word) :
    (∃ i, w=power i ∧ Front s w (i+1) false) ∨ ∃ i, Front s w (i+1) true := by
  induction w with
  | start =>
    left
    refine ⟨0,rfl,fun {a l} v z => ⟨[],rfl,fun x => ?_⟩⟩
    rw [SingleList.front,blocks,List.append_nil]
    exact (fire c.d a x z).trans (.ap (.ap (.refl _) (read v z s.w)) (.refl _))
  | L w ih =>
    rcases ih with ⟨i,rfl,h⟩|⟨i,h⟩
    · exact .inl ⟨i+1,rfl,grow c h⟩
    exact .inr ⟨i,grow c h⟩
  | D w ih =>
    right
    rcases ih with ⟨i,_,h⟩|⟨i,h⟩
    · exact ⟨i,fix h⟩
    exact ⟨i,fix h⟩

theorem final (c : Case s) : ∃ i, Front s s.w (i+1) true := by
  rcases initial c s.w with ⟨i,e,_⟩|h
  · exact (c.d.hasD i e).elim
  exact h

end FrontierResearch.SingleUnitFront

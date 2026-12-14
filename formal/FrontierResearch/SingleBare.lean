import FrontierResearch.SingleLastD
import FrontierResearch.SingleDiagonal

/-! The marked head reached by freezing is bare whenever a separate conversion identifies the result with the bare name. -/
namespace FrontierResearch.SingleBare
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleVisible (Eqn eqn switch)
open SingleSeen (Seen)
open SingleYield (lift)
open SingleWord

def Dead (c : Row) (p : Raw) := ∀ l, Path c (stack p l) X → False

theorem exactLength (s : Seen c p n) (a : Path c p X) : End c p n := by
  induction s with
  | done t => rw [SingleVisible.stuck_eq a t];exact .done
  | more m _ ih =>
    cases a with
    | done => exact (stuck m rfl).elim
    | more v r =>
      cases SingleSuffix.unique m v
      exact .more m (ih r)

theorem freeze (s : End c (stack (p ⋄ q) l) n) (v : Eqn c q X)
    (a : old p) (g : Every old l) :
    ∃ i, i ≤ n ∧ End c (stack (p ⋄ X) l) i := by
  obtain ⟨i,e,t⟩ := SingleFreeze.shorter (SingleSeen.bare s) a g
  exact ⟨i,e,exactLength t (switch (SingleVisible.right p v) (path s))⟩

theorem noArgs (e : Path c (stack X l) X) : l = [] := by
  cases l with
  | nil => rfl
  | cons => exact (SingleVisible.applied (l := _) e).elim

theorem noEmpty (w : Partial p) (s : Path c p X) : False := by
  obtain ⟨_,g⟩ := count s
  exact SingleVisible.short w g

theorem extend (x : Raw) (h : Dead c p) : Dead c (p ⋄ x) := fun l => h (x :: l)

theorem follows (p : Raw) (f : Path c p q) (v : Dead c q) : Dead c p :=
  fun _ t => v _ (switch (eqn f) t)

theorem applied (a : 1 ≤ l.length) : Dead c (stack X l) := by
  intro t h
  rw [← stack_append] at h
  have b := congrArg List.length (noArgs h)
  rw [List.length_append,List.length_nil] at b
  omega

theorem live (h : old a) (v : Path c (a ⋄ X) X) (q : Raw) : Path c (a ⋄ q) q := by
  have go {p r} (e : Path c p r) : Path c (SingleFreeze.put q p) (SingleFreeze.put q r) := by
    induction e with
    | done => exact .done
    | more m _ ih => exact .more (SingleFreeze.step _ m) ih
  have u := go v
  change Path c (SingleFreeze.put q a ⋄ q) q at u
  rw [SingleFreeze.plain q h] at u
  exact u

theorem congr (e : Eqn c p q) (w : Word) : Eqn c (form p z w) (form q z w) := by
  induction w with
  | start => exact .ap e (.refl _)
  | L _ h => exact .ap e h
  | D _ h => exact .ap h e

open SingleBalance (score)
open SingleDiagonal (iter)

def Bad (w : Word) := ∀ d, score w = some d → d = 0

theorem ifIdentity (a1 : old a) (v : Path c (a ⋄ X) X) (w : Word) :
    Dead c (form a X w) ∨ (Eqn c (form a X w) X ∧ ∃ d, score w = some (d+1)) := by
  induction w with
  | start => exact .inr ⟨eqn v,0,rfl⟩
  | L w ih =>
    have q := live a1 v (form a X w)
    rcases ih with d | ⟨e,n,b⟩
    · exact .inl (follows _ q d)
    · exact .inr ⟨(eqn q).trans e,n+1,by rw [score,b];rfl⟩
  | D w ih =>
    left
    rcases ih with d | ⟨e,_,_⟩
    · exact extend a d
    · exact fun l h => SingleVisible.applied (l := l)
        (switch (SingleVisible.left e a) (l := l) h)

theorem kPush (h : Dead c p) : Dead c (.k ⋄ p) := by
  intro t v
  cases t with
  | nil => exact noEmpty .k1 v
  | cons x t => exact h t (switch (eqn (Path.more (Step.k (p := p) (q := x)) .done)) v)

theorem ifK (c : Row) (w : Word) :
    Dead c (form .k X w) ∨ ∃ d, score w = some d ∧ Eqn c (form .k X w) (iter .k X d) := by
  induction w with
  | start => exact .inr ⟨1,rfl,.refl _⟩
  | L w ih =>
    rcases ih with g | ⟨n,e,v⟩
    · exact .inl (kPush g)
    · exact .inr ⟨n+1,by rw [score,e];rfl,SingleVisible.right .k v⟩
  | D w ih =>
    rcases ih with g | ⟨n,e,v⟩
    · exact .inl (extend _ g)
    · cases n with
      | zero =>
        exact .inl (fun l h => SingleVisible.applied (l := l)
          (switch (SingleVisible.left v .k) h))
      | succ n =>
        refine .inr ⟨n,by rw [score,e],?_⟩
        exact (SingleVisible.left v .k).trans (k_two _ _)

end FrontierResearch.SingleBare

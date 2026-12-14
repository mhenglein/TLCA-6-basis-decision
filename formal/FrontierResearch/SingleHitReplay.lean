import FrontierResearch.SingleSolitary
import FrontierResearch.SingleSpelling

/-! Replay to either bare atom after replacing marked hits with arbitrary terms. A computation reaching either atom could never enter a hit. -/
namespace FrontierResearch.SingleHitReplay
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleHead (Hit Later hit_ap hit_step later_ap later_step no_hit)
open SingleValid (Large Avoids noF notF onX converge stable noLater falseBig)
open SingleYield (ap lift)
open SinglePairing (stack_hit back)
open SingleStation (Network)
open SingleWord (Word rule form net)
open SingleShape (dot)
open SingleArity (trans)


inductive Replace (c : Row) : Raw → Raw → Prop
  | same : Replace c p p
  | hit : Hit c p → Replace c p q
  | ap : Replace c a v → Replace c x y → Replace c (a ⋄ x) (v ⋄ y)

theorem body (r : Replace c a p) (g : Replace c x q) (h : Replace c y z) (d : Row) :
    Replace c (run a x y d) (run p q z d) := by
  induction d with
  | leaf i =>
    match i with
    | none => exact h
    | some none => exact g
    | some (some none) => exact r
  | fork _ _ f g => exact .ap f g

theorem parts (h : Replace c (p ⋄ q) x) :
    Hit c (p ⋄ q) ∨ ∃ a b, x=a ⋄ b ∧ Replace c p a ∧ Replace c q b := by
  cases h with
  | same => exact .inr ⟨_,_,rfl,.same,.same⟩
  | hit v => exact .inl v
  | ap g h => exact .inr ⟨_,_,rfl,g,h⟩

theorem simulate (s : Step c p q) (h : Replace c p x) :
    Hit c p ∨ ∃ y, Step c x y ∧ Replace c q y := by
  induction s generalizing x with
  | left m ih =>
    rcases parts h with v|⟨_,_,rfl,a,b⟩
    · exact .inl v
    rcases ih a with v|⟨_,e,g⟩
    · exact .inl (hit_ap v _)
    exact .inr ⟨_,.left e,.ap g b⟩
  | k =>
    rcases parts h with v|⟨_,_,rfl,a,_⟩
    · exact .inl v
    rcases parts a with v|⟨_,_,rfl,b,r⟩
    · exact .inl (hit_ap v _)
    cases b with
    | same => exact .inr ⟨_,.k,r⟩
    | hit v => exact .inl (hit_ap (hit_ap v _) _)
  | u =>
    rcases parts h with v|⟨_,_,rfl,a,hz⟩
    · exact .inl v
    rcases parts a with v|⟨_,_,rfl,b,hb⟩
    · exact .inl (hit_ap v _)
    rcases parts b with v|⟨_,_,rfl,e,ha⟩
    · exact .inl (hit_ap (hit_ap v _) _)
    cases e with
    | same => exact .inr ⟨_,.u,body ha hb hz c⟩
    | hit v => exact .inl (hit_ap (hit_ap (hit_ap v _) _) _)

theorem replay (v : Path c p q) (u : q=X ∨ q=.u) (g : Replace c p x) : Path c x q := by
  have no : ¬Hit c q := by
    rcases u with rfl|rfl
    · exact no_hit rfl
    rintro ⟨_,m,e⟩
    cases m with
    | done => contradiction
    | more s _ => cases s
  induction v generalizing x with
  | done =>
    rcases u with rfl|rfl <;> cases g with
    | same => exact .done
    | hit h => exact (no h).elim
  | more m t ih =>
    rcases simulate m g with h|⟨_,e,b⟩
    · exact (no (preserve (P := Hit c) (fun s => (hit_step s).mp) t ((hit_step m).mp h))).elim
    exact .more e (ih u b no)

theorem operands (v : Every (Hit c) l) (n : l.length=t.length) (h : Replace c x y) :
    Replace c (stack x l) (stack y t) := by
  induction l generalizing t x y with
  | nil =>
    cases t with
    | nil => exact h
    | cons => contradiction
  | cons a l ih =>
    cases t with
    | nil => contradiction
    | cons p t => exact ih (t := t) (x := x ⋄ a) (y := y ⋄ p) (pop v).2 (Nat.succ.inj n) (.ap h (.hit (pop v).1))

theorem again (v : Every (Hit c) l) (n : l.length=t.length)
    (h : Path c (stack x l) q) (u : q=X ∨ q=.u) : Path c (stack x t) q :=
  replay h u (operands v n .same)

end FrontierResearch.SingleHitReplay

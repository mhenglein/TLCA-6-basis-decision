import FrontierResearch.SingleHitEmit

/-! Control every shorter hit prefix by replay. If U is reached just before the final two slots, reapply the same replay under one more input. -/
namespace FrontierResearch.SingleHitPrefix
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

open SingleHitReplay (again)

open SingleHitValid (Safe Standard Exceptional fromValid prior)

open SingleHitGrammar (Starts row fire hit)

open SingleHitEmit (Out join)

def Clear (c : Row) (y : Raw) (n : Nat) :=
  ∀ l : List Raw, Every (Hit c) l → l.length ≤ n → Avoids c (stack y l)

theorem laterStack (v : Later c p) (l : List Raw) : Later c (stack p l) := by
  induction l generalizing p with
  | nil => exact v
  | cons _ _ ih => exact ih (later_ap v _)

theorem afterU (h : Every (Hit (row w)) l) (e : 0<l.length)
    (g : Hit (row w) v) : Later (row w) (stack .u l ⋄ v) := by
  cases l with
  | nil => contradiction
  | cons a l =>
    cases l with
    | nil => exact SingleHitGrammar.later g a
    | cons p l => exact later_ap (laterStack (SingleHitGrammar.later (pop (pop h).2).1 a) l) v

theorem noBad (u : Every (Hit (row w)) l) (g : Hit (row w) v)
    (f : ∀ z, Out (row w) y (run v q z (row w)) l.length)
    (no : ¬ Safe (row w) (stack y l ⋄ v ⋄ q)) : Clear (row w) y l.length := by
  intro t h n
  have m : t.length = (l.take t.length).length := by rw [List.length_take,Nat.min_eq_left n]
  have e : stack y l=stack (stack y (l.take t.length)) (l.drop t.length) :=
    by rw [← stack_append,List.take_append_drop]
  constructor
  · intro r
    have p := lift (again h m r (.inl rfl)) (l.drop t.length)
    rw [← e] at p
    exact no (.big ⟨_,_,_,lift p [v,q],remains _ rfl⟩)
  intro r
  by_cases a : t.length=l.length
  · have i : Safe (row w) (.u ⋄ v ⋄ q) := by
      apply Safe.all
      intro z
      obtain ⟨j,b,d,path⟩ := f z
      exact prior (SingleArity.trans path (again h (a.trans b.symm) r (.inr rfl))) .u
    exact no (prior (lift (again h a r (.inr rfl)) [v,q]) i)
  have p := lift (again h m r (.inr rfl)) (l.drop t.length)
  rw [← e] at p
  have j : Every (Hit (row w)) (l.drop t.length) := fun x b => u x (List.mem_of_mem_drop b)
  have k := afterU j (by rw [List.length_drop];omega) g
  exact no (prior (lift p [v,q]) (.late (later_ap k _)))

theorem extend (h : Safe c y) (e : Clear c y n) (u : Every (Hit c) l)
    (m : l.length ≤ n+1) : Safe c (stack y l) := by
  induction l generalizing y n with
  | nil => exact h
  | cons a t ih =>
    have i := pop u
    have k := e [] (nil _) (Nat.zero_le _)
    have v : Safe c (y ⋄ a) := .ap h (.late ⟨0,i.1⟩) (fun _ => k)
    rw [List.length_cons] at m
    cases n with
    | zero =>
      have p : t=[] := List.eq_nil_of_length_eq_zero (by omega)
      subst t
      exact v
    | succ n =>
      apply ih v (n := n) _ i.2 (by omega)
      exact fun l j p => e (a::l) (push i.1 j) (Nat.succ_le_succ p)

end FrontierResearch.SingleHitPrefix

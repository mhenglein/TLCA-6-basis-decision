import FrontierResearch.SingleBlankPass

/-! Feed the full word through an appender whose first entry selects the bottom. Delay the inner and outer functions separately, then remove the stripped prefix. -/
namespace FrontierResearch.SingleBlankCompose
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleOneLoad (C)
open SingleOneTail (Route base)
open SingleSeries (list old_pad)
open SingleMany (first more operands carry)
open SingleBalance (Balanced)
open SingleHot (HasD)
open SingleTail (shift)

open SingleBlankBase (Layers Scope Data B eval rank encode count noLead low)
variable {s : Spec} {v : Layers} {w : Word} {a p x y z u : T n}

open SingleBlankTrigger (Acts cost fire basic trigger single range scale)

open SingleBlankLayer (acts inc width)

open SingleBlankChoice (selectAt forward fixed gain leading seed tip oldForward oldAt)

open SingleBlankPeel (phase small arg oldArg)
open SingleWordChain (Known All Delay)
open SinglePump (Deep)

open SingleOnePass (take)
open SingleBlankDepth (delay)

open SingleBlankSelect (Select High)

open SingleBlankReach (Safe ready)
open SingleOnePass (Free recover)
open SingleWordChain (controls)
open SingleWordPeel (Supply)
open SingleOneTail (term)

open SingleBlankPass (spare bottom full carries)
open LastBlock (basis)

theorem send (d : Data s) (c : Supply s) (sel : Select s d.v i)
    (u : Free s id) {g : T 3} (og : Known s g) :
    ∃ a, Known s a ∧ ∀ x, Conv (spell a (term s s.w x) s.w) (g ⬝ base s d.a x) := by
  let j := i*controls s
  let l := J s*(j+1)+D s-1
  have b : i ≤ l := by
    have m : i ≤ j := Nat.le_mul_of_pos_right i (SingleWordPeel.positive s)
    have n := Nat.le_mul_of_pos_left (j+1) (show 0 < J s from positive _)
    unfold l;omega
  obtain ⟨r,m,w⟩ := u (l-i) og
  obtain ⟨p,z,t⟩ := sel m
  obtain ⟨v,e,h⟩ := SingleWordOpen.flip (c.flip 0) z
  obtain ⟨a,k,f⟩ := spare c e i
  refine ⟨a,k,fun x => ?_⟩
  have q : Added (term s s.w x ⬝ p) l (spell a (term s s.w x) s.w) :=
    carries (j := j) (fun x => shift (h x) (f x)) _ _
  rw [show l=i+(l-i) by omega] at q
  obtain ⟨_,b,r⟩ := SingleOnePass.take q
  rw [SingleOneTail.term,SingleBlankBase.writes d x] at b
  exact w (shift (t b) r)

theorem compose (d : Data s) (c : Supply s) (sel : Select s d.v i)
    {g : T 3} (og : Known s g) : Free s (fun x => g ⬝ x) := by
  have h := bottom d c sel
  have u : Free s id := recover c h d.adds h (fun r => r)
  refine recover c h d.adds ?_ (fun e => .ap (.refl _) e)
  obtain ⟨a,z,w⟩ := send d c sel u og
  intro l p o
  obtain ⟨b,r,k⟩ := u (R s) o
  obtain ⟨q,v,t⟩ := full u l (allowed z r)
  refine ⟨q,v,fun e => ?_⟩
  exact (t e).trans ((k (give s a b _)).trans (.ap (.refl _) (w _)))

theorem sufficient (d : Data s) (safe : Safe s) (deep : Deep (row s)) :
    Complete (basis (row s)) := by
  have u := SingleBlankDepth.all d deep
  have c : Supply s := ⟨delay d u,SingleWordChain.pack d.balance u d.counts.2⟩
  obtain ⟨_,sel⟩ := ready d u safe
  have f : Known s Cancel.f := ⟨_,Consume.Tree.name (d := 2) none,rfl⟩
  have g : Known s Cancel.g := ⟨_,Consume.Tree.name (d := 2) (some none),rfl⟩
  apply (SingleUniform.two_tests _).mpr
  constructor
  · obtain ⟨_,⟨a,l,rfl⟩,k⟩ := SingleWordOpen.flip (c.flip 0) f
    exact ⟨_,l,k _⟩
  · obtain ⟨_,⟨a,l,rfl⟩,k⟩ := compose d c sel g 0 f
    exact ⟨_,l,k (.same (.refl _))⟩

end FrontierResearch.SingleBlankCompose

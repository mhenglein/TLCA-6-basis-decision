import FrontierResearch.SingleWordPeel
import FrontierResearch.SingleSolitary

/-! Two open tests for a final run of at least two D's followed by one or more L's. The construction may freely use both older parameters. Its input is fresh. -/
namespace FrontierResearch.SingleWordOpen
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U sigma appends)
open SingleWordLoad (finish)
open SingleWordChain (Known Delay)
open SingleWordPeel (Supply unchanged wrap)
open SingleBalance (Balanced)
open LastBlock (basis)
variable {s : Spec} {w : Word} {a b : T 3}

theorem flip (v : Delay s 0) {b} (o : Known s b) :
    ∃ p, Known s p ∧ ∀ x, Conv (p ⬝ x) (x ⬝ b) := by
  obtain ⟨p,q,e⟩ := v o
  exact ⟨p,q,fun _ => e (.same (.refl _))⟩

theorem beginning (e : ∀ x, Conv (a ⬝ x) (x ⬝ b)) (x : T 3) (w : Word) :
    Added (x ⬝ b) (lefts w+rights w-1) (spell a x w) := by
  induction w with
  | start => exact .same (e _)
  | L w ih =>
    have h := positive w
    rw [lefts,rights,show lefts w+1+rights w-1 = lefts w+rights w-1+1 by omega]
    exact .push ih (e _)
  | D w ih =>
    have h := positive w
    rw [lefts,rights,show lefts w+(rights w+1)-1 = lefts w+rights w-1+1 by omega]
    exact .push ih (.refl _)

theorem compose (v : Supply s) (e : s.w = finish w (j+1))
    (z : ∀ x : T 3, Added x t (sigma s w x)) {f g} (hf : Known s f) (hg : Known s g) :
    ∃ p, Known s p ∧ ∀ x, Conv (p ⬝ x) (f ⬝ (g ⬝ x)) := by
  obtain ⟨q,u,r⟩ := unchanged v e z (J s+D s-2) hg
  obtain ⟨a,o,h⟩ := flip (v.flip 0) (SingleSeries.old_pad (M s) u)
  obtain ⟨b,d,m⟩ := unchanged v e z (R s) hf
  obtain ⟨p,l,k⟩ := wrap v e z 0 (allowed o d)
  refine ⟨p,l,fun x => ?_⟩
  have h1 : 2 ≤ lefts s.w := by rw [e]; exact SingleWordLoad.two _ _
  have y := beginning h (U s ⬝ x) s.w
  rw [show lefts s.w+rights s.w-1 = J s+D s-2+1 by unfold J D;omega] at y
  obtain ⟨c,j⟩ := strip y
  have a' := r (SingleTail.shift (select s x q c) j)
  have b' := m (give s a b (U s ⬝ x))
  exact (k (.same (.refl _))).trans (b'.trans (.ap (.refl _) a'))

theorem test (h : 2 ≤ s.m) (e : s.w = finish w (j+1)) (v : Supply s) :
    Complete (basis (row s)) := by
  have f : Known s Cancel.f := ⟨_,Consume.Tree.name (d := 2) none,rfl⟩
  have g : Known s Cancel.g := ⟨_,Consume.Tree.name (d := 2) (some none),rfl⟩
  obtain ⟨_,z⟩ := appends h w 3
  apply (SingleUniform.two_tests _).mpr
  constructor
  · obtain ⟨_,⟨p,l,rfl⟩,k⟩ := flip (v.flip 0) f
    exact ⟨_,l,k _⟩
  · obtain ⟨_,⟨p,l,rfl⟩,k⟩ := compose v e z f g
    exact ⟨_,l,k _⟩

theorem rightsTwo (w : Word) (j : Nat) : 2 ≤ rights (finish w j) := by
  induction j with
  | zero => rw [finish,rights,rights];omega
  | succ _ ih => exact ih

theorem sufficient (h : 2 ≤ s.m) (e : s.w = finish w (j+1)) (g : Balanced s.w d)
    (u : SinglePump.Deep (row s)) : Complete (basis (row s)) := by
  have all : SingleWordChain.All s :=
    fun t => SingleDepth.supply (SingleWordShift.depths h e g u t) 2
  have one : 1 ≤ D s := by unfold D;rw [e];exact Nat.le_trans (by decide) (rightsTwo _ _)
  exact test h e ⟨SingleWordChain.delay h e g all,SingleWordChain.pack g all one⟩

theorem criterion (h : 2 ≤ s.m) (e : s.w = finish w (j+1)) (g : Balanced s.w (d+1)) :
    Complete (basis (row s)) ↔ SingleNet.Beats (row s) (J s) (D s+R s) :=
  ⟨fun a => SingleNet.required a _ _ (positive _),
    fun v => sufficient h e g ((SingleWordDepth.criterion g).mpr v)⟩

theorem direct (h : 2 ≤ s.m) (e : s.w = finish w (j+1)) (g : Balanced s.w (d+1))
    (f : R s < d+1) : Complete (basis (row s)) :=
  sufficient h e g (SingleWordDepth.direct g f)

end FrontierResearch.SingleWordOpen

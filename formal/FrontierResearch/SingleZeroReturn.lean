import FrontierResearch.SingleZeroReset

/-! Applied equality suffices for each selector control, even if the control itself depends on the current input. -/
namespace FrontierResearch.SingleZeroReturn
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankChoice (fixed)
variable {v : Layers}
open SingleZeroSelector (bound sel Returns)
open SingleZeroPeel (state)
open SingleZeroFrame (Frame wide)
variable {b : Frame s}
open SingleZeroEntries (second atSelector)
open SingleZeroResponse (Sends Response respond)
open SingleZeroApply (bare part onK)

theorem atU (r : Response b x f l) : Conv (app (U s) l) (state s f) := by
  have := wide b
  exact bare (i := 0) r (second r.table) (by omega)

theorem usingSel (r : Response b x f l) (h : bound s v ≤ bound s b.d.v) :
    Conv (app (fixed s (sel s v)) l) (state s f) := by
  obtain ⟨i,a,q⟩ := SingleZeroSelector.form s v
  have := SingleBlankTrigger.range s
  have := b.high
  have := wide b
  rcases q with ⟨m,e⟩ | ⟨m,z,e⟩
  · rw [fixed,e,← SingleLength.pad_add]
    exact bare r (atSelector r.table (by omega) (by omega)) (by omega)
  rw [fixed,e,← SingleLength.pad_add]
  exact part r (atSelector r.table (by unfold R at m;omega) (by omega)) (by omega) z

theorem returns (u : Sends b x f) : Returns s (bound s b.d.v) (state s f) := by
  constructor
  · intro p h
    obtain ⟨l,e,r⟩ := respond u p
    apply e.trans
    rcases h with rfl|rfl|⟨a,rfl⟩
    · exact onK r
    · exact atU r
    exact SingleZeroReset.partialReset r _
  intro v p h g
  obtain ⟨l,e,r⟩ := respond u p
  have j := usingSel r h
  have m := r.len
  have := wide b
  obtain ⟨z,t,rfl⟩ := SingleDeck.nonempty (l := l) (by omega)
  have q := (g z).trans (SingleZeroSelector.same s v z).symm
  exact e.trans ((lift q t).trans j)

end FrontierResearch.SingleZeroReturn

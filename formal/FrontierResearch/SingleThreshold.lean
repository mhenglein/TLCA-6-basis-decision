import FrontierResearch.SingleParityRead

/-! The whole last-repeat family. One projection above the number of
trailing blocks, equivalently one net gain above it, leaves only the
order and depth-parity tests. The witness search remains unbounded. -/
namespace FrontierResearch.SingleThreshold
open T SingleWire SingleGrade SingleCompose3
open SingleShape (once)
open SingleTail (Form row ready)
open SingleCopy (allowed)
open SinglePath (aligned)
open SingleNet (Beats)
open LastBlock (basis)

variable {f : Form}

theorem period (a : allowed f) (h : High f) : Per f 2 := by
  cases s : f.swap with
  | true => exact SingleOuterB.parity s h
  | false => exact SingleTMark.parity s h (a.resolve_left (by simp [s]))

theorem finish (a : allowed f) (h : High f) (b : aligned false (row f) = false) :
    Complete (basis (row f)) := by
  have e := period a h
  rcases even a e (base h) with d | done
  · have r : R f%2 = 1 := by unfold R; omega
    obtain ⟨t⟩ := obtain_three (odd e) r
    have v : (SingleLink.Fit f ∧ Nonempty (Turn f)) ∨ Complete (basis (row f)) := by
      cases s : f.swap with
      | true => exact SingleBSwap.result t s h r
      | false => exact SingleTSwap.result s h r (a.resolve_left (by simp [s]))
    rcases v with ⟨fit,⟨l⟩⟩ | yes
    · obtain ⟨s⟩ := SinglePair3.kit t l fit (odd e)
      obtain ⟨p,o,g⟩ := SingleParityRead.identity s b
      obtain ⟨q,j,w⟩ := odd e (2*R f+1) (by omega)
      exact (SingleCriterion.criterion f).mpr
        ⟨a,SinglePump.represent (ready o j) (grow g w (by unfold R; omega))⟩
    exact yes
  exact done

theorem depth (f : Form) :
    Complete (basis (row f)) ↔ allowed f ∧ aligned false (row f) = false ∧ High f := by
  constructor
  · intro h
    refine ⟨((SingleCriterion.criterion f).mp h).1,?_,R f+1,Nat.lt_succ_self _,
      SingleDepth.supply (h _) 0⟩
    exact Bool.eq_false_iff.mpr (fun e => SinglePath.odd e h)
  rintro ⟨a,b,t⟩
  exact finish a t b

theorem trace (f : Form) :
    Complete (basis (row f)) ↔
      allowed f ∧ aligned false (row f) = false ∧ Beats (row f) 1 (R f) := by
  constructor
  · intro h
    have v := (depth f).mp h
    exact ⟨v.1,v.2.1,SingleNet.required h 1 _ (Nat.le_refl _)⟩
  rintro ⟨a,b,v⟩
  obtain ⟨d,z,p⟩ := (SingleGain.last f).mpr v (R f+1)
  exact finish a ⟨d,z,SingleDepth.supply p 0⟩ b

theorem last (o : once c) :
    Complete (basis c) ↔
      (∃ i ps qs r, c = SingleRetract.row i ps qs r) ∨
      (∃ f, c = row f ∧ allowed f ∧ aligned false c = false ∧ Beats c 1 (R f)) := by
  constructor
  · intro h
    rcases (SingleCriterion.last o).mp h with yes | ⟨d,e,_⟩
    · exact .inl yes
    subst c
    exact .inr ⟨d,rfl,(trace d).mp h⟩
  rintro (⟨i,ps,qs,r,rfl⟩ | ⟨f,rfl,g⟩)
  · exact SingleRetract.complete i ps qs r
  exact (trace f).mpr g

/-- No alignment or order condition is needed for amplification. -/
theorem high (f : Form) : High f ↔ Beats (row f) 1 (R f) := by
  constructor
  · rintro ⟨d,h,p,o,v⟩
    have g := grow (f := f) v v (i := d+d-R f) (by omega)
    have w := SinglePump.represent (ready o o) g
    exact ⟨_,_,SingleNet.bare w,by rw [Nat.one_mul]; omega⟩
  intro b
  obtain ⟨d,z,p⟩ := (SingleGain.last f).mpr b (R f+1)
  exact ⟨d,z,SingleDepth.supply p 0⟩

/-- A sharp uniform exclusion statement on the surviving shapes.
The bound is on the difference in arities and holds on all stacks
of the specified inert inputs. No bound on the program is assumed. -/
theorem bounded (a : allowed f) (b : aligned false (row f) = false) :
    ¬ Complete (basis (row f)) ↔
    ∀ n m, SingleNet.Probe (row f) n m → n ≤ m+R f := by
  constructor
  · intro v n m h
    by_cases e : n ≤ m+R f
    · exact e
    exact False.elim (v ((trace f).mpr ⟨a,b,n,m,h,by rw [Nat.one_mul]; omega⟩))
  intro e h
  obtain ⟨n,m,p,v⟩ := ((trace f).mp h).2.2
  have t := e n m p
  rw [Nat.one_mul] at v
  omega

end FrontierResearch.SingleThreshold

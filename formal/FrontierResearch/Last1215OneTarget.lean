import FrontierResearch.Last1215Decision

/-! On this family U K K always represents the closed identity.
The next projection beyond K already detects halting. -/
namespace FrontierResearch.Last1215
open TriadRows (Row kr gr hole)
open Diagonal (CL)
open RankMachine (tag choice)
open SingleArbitrary1215 (select)
open SingleArbitrary1215 (series tally universal selfInput atConstant indexOf largeConstant)
open Turing (TM Runs Correct)
open SinglePayload (hits)
open SingleFollow (fst snd thd)

open T
open LastBlock (basis)
open SingleTrace
open SingleFollowHead (extract)
open SingleArbitrary1215 (rawPath ones)
open Cancel (steps_conv)

def firstOfThree : T 0 := lam (lam (lam (var (some (some none)))))

theorem identity (m : CL) (h : Nat) : Represents (input m h) (lam (var none)) := by
  let c := body m h
  apply (SingleProbe.exact_test c 0).mpr
  let p := Raw.u ⋄ .k ⋄ .k
  have v : Path c (p ⋄ F) F := .more .u (.more (.left .k) (.more .k .done))
  exact ⟨p,⟨⟨trivial,trivial⟩,trivial⟩,v⟩

theorem needsPass {c : Row} (t : Represents (basis c) firstOfThree) :
    ∃ p n, SingleFollow.Pass c p X [F,F] [] n := by
  obtain ⟨_,v,eq⟩ := t
  obtain ⟨p,o,rep⟩ := SingleTrace.from_built v
  have a := Cancel.conv_substitute eq (n:=2) Empty.elim
  rw [← rep] at a
  let x := interp c X
  let y := interp c F
  let b : T 3 := var (some (some none))
  have v₁ := (Conv.ap a (.refl x)).trans (Conv.beta (lam (lam b)) x Empty.elim)
  have v₂ := (Conv.ap v₁ (.refl y)).trans (Conv.beta (lam b) y (FrontierResearch.cons x Empty.elim))
  have v₃ := (Conv.ap v₂ (.refl y)).trans
    (Conv.beta b y (FrontierResearch.cons y (FrontierResearch.cons x Empty.elim)))
  have s : Path c (p ⋄ X ⋄ F ⋄ F) X := bare v₃
  have f : old F := fun t => nomatch t
  obtain ⟨l,n,g,u⟩ := extract (p:=p) (e:=[F,F]) (r:=[]) s o
    (SingleExtract.push f (SingleExtract.push f (SingleExtract.nil _)))
  cases List.length_eq_zero_iff.mp u
  exact ⟨_,_,g⟩

theorem needsTest {m : CL} {h : Nat} (le : Enough m h)
    (v : Represents (input m h) firstOfThree) : Conv (ClosedTest m h) k := by
  obtain ⟨p,n,u⟩ := needsPass v
  have s : ¬Rejects (body m h) (start m) := fun no =>
    blocksTwo (pureBlock m h) (safe le.1 le.2 no) u
  apply Classical.byContradiction
  intro bad
  apply s
  intro a b z go result
  have f : Morph (@Body.fork 3) T.ap
      (fun d t => Parallel.Steps (interp (body m h) (SingleTrace.run a b z d)) t) :=
    ⟨fun i j => i.app j⟩
  have path := f.test (k := kRow) (g := gRow) (K := k) (G := ruleTerm m h 2)
    (rawPath go.1) (rawPath go.2) m
  exact bad ((steps_conv path).symm.trans (steps_conv (rawPath result)))

theorem targetIff {m : CL} {w : Nat} (le : Enough m (2*w)) :
    Represents (input m (2*w)) firstOfThree ↔ Complete (input m (2*w)) := by
  refine ⟨fun v => ?_,fun c => c _⟩
  have e := needsTest le v
  have t := ((Conv.ap (Conv.ap e (.refl name)) (.refl k)).trans (k_two name k))
  obtain ⟨i,p⟩ := Timed.measure (Head.expose_name t)
  apply (exactTest le).mpr
  refine backwards (j := 0) (i := i) (acts m (2*w) 2) ?_
  rw [startJob]
  exact p

theorem targetAt (i : Nat) : Represents (family i) firstOfThree ↔ question i :=
  targetIff (room i)

theorem targetHalts (M : TM n a) (xs : List Bool) :
    Represents (family (indexOf M xs)) firstOfThree ↔ ∃ b, Runs M xs b :=
  (targetAt _).trans (seriesHalts M xs)

theorem targetUndecidable (M : TM n a)
    (ok : ∀ d : Body 3, promise d → ∃ b, Runs M (Binary.inputBits [⟨3,d⟩,K]) b ∧
      (b = true ↔ Represents [⟨3,d⟩,K] firstOfThree)) : False := by
  apply seriesUndecidable M
  intro i
  obtain ⟨b,run,h⟩ := ok (rowAt i) (promised _ _)
  exact ⟨b,run,h.trans (targetAt i)⟩

theorem targetCountUndecidable (M : TM n a)
    (ok : ∀ i, ∃ b, Runs M (ones (hits thd (rowAt i))) b ∧
      (b = true ↔ Represents (family i) firstOfThree)) : False := by
  apply countUndecidable M
  intro i
  obtain ⟨b,run,h⟩ := ok i
  exact ⟨b,run,h.trans (targetAt i)⟩

end FrontierResearch.Last1215

import FrontierResearch.Last1215OneTarget
import FrontierResearch.SingleNet

/-! Sharp form of the C056 obstruction. The test has two distinct
inert names and the returned operands need not be inert or closed.
Replace the head marker by precisely as many K wrappers as its final
arity. This retains the gain while providing an activation to bare X. -/
namespace FrontierResearch.Last1215
open SingleTrace SingleFollow SingleFollowHead SingleTimeBase
open SingleHead (add)
open SingleExtract (stack)
open SingleStore (closed)
open SingleNet (Probe Beats)
open TriadRows (Row)
open Diagonal (CL)
open Turing (TM Runs)
open SingleArbitrary1215 (indexOf)

variable {c : Row} {p q a b z : Raw} {e : List Raw} {n r h j : Nat} {m : CL}

def delayName (r : Nat) : Raw := pad Raw.ap .k r X

def subMarker (r : Nat) : Raw → Raw
  | .name none => F
  | .name (some _) => delayName r
  | .k => .k
  | .u => .u
  | t ⋄ s => subMarker r t ⋄ subMarker r s

theorem markClosed (r : Nat) (cl : closed p) : subMarker r p = p ∧ old p := by
  induction p with
  | name => cases cl
  | k | u => exact ⟨rfl,trivial⟩
  | ap t s l d =>
    obtain ⟨u,v⟩ := l cl.1
    obtain ⟨w,y⟩ := d cl.2
    exact ⟨by simp only [subMarker,u,w],v,y⟩

theorem markRun (r : Nat) (d : Row) :
    subMarker r (SingleTrace.run a b z d) = SingleTrace.run (subMarker r a) (subMarker r b) (subMarker r z) d := by
  induction d with
  | leaf i =>
    match i with
    | none | some none | some (some none) => rfl
  | fork d f l t => simp only [subMarker,SingleTrace.run,l,t]

theorem markStep (r : Nat) (v : Step c p q) : Step c (subMarker r p) (subMarker r q) := by
  induction v with
  | k => exact .k
  | u => rw [markRun]; exact .u
  | left _ ih => exact .left ih

/-- The selected filler is returned after exactly the advertised number of erasures. -/
theorem delayOn (c : Row) (r : Nat) (e : List Raw) (l : e.length = r) :
    On c (delayName r) e r := by
  induction r generalizing e with
  | zero => exact .hit l
  | succ r ih =>
    cases e with
    | nil => contradiction
    | cons a e =>
      change On c (.k ⋄ delayName r) (a::e) (r+1)
      rw [Nat.add_comm r 1]
      exact .right .k (ih _ (Nat.succ.inj l))

theorem delayLength (v : On c (delayName r) e j) : e.length = r := by
  induction r generalizing e j with
  | zero => cases v with | hit l => exact l
  | succ r ih =>
    change On c (.k ⋄ delayName r) e j at v
    rcases parts v with a | ⟨_,_,_,_,t,w⟩
    · cases a
    cases t with
    | step a _ => cases a
    | k => exact congrArg Nat.succ (ih w)

theorem markEnd (c : Row) (v : SingleTrace.Neutral (some none) q j)
    (l : j + e.length = r) : On c (subMarker r q) e r := by
  induction v generalizing e with
  | base => exact delayOn c r e (by omega)
  | @arg p a j h ih =>
    exact .left (ih (e := subMarker r a :: e) (by simp only [List.length_cons]; omega))

theorem markPath (v : Path c p q) (h : SingleTrace.Neutral (some none) q r) :
    ∃ t, On c (subMarker r p) [] t := by
  induction v with
  | done => exact ⟨r,markEnd c h (Nat.add_zero _)⟩
  | more s _ ih =>
    obtain ⟨t,y⟩ := ih h
    exact ⟨_,SingleFollow.push (markStep r s) y⟩

theorem markAdd (p : Raw) (n r : Nat) :
    subMarker r (add p n) = stack (subMarker r p) (List.replicate n F) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [SingleHead.add,ih,List.replicate_succ]
    rfl

theorem probePass (cl : closed p) (w : Path c (add (p ⋄ F) n) q)
    (h : SingleTrace.Neutral (some none) q r) :
    ∃ e t u, Pass c p (delayName r) (List.replicate n F) e t ∧
      On c (delayName r) e u := by
  obtain ⟨_,l⟩ := markPath w h
  obtain ⟨eq,op⟩ := markClosed r cl
  rw [markAdd,subMarker,eq] at l
  have oldF : SingleExtract.Every old (List.replicate n F) := by
    intro t ht
    have e := (List.mem_replicate.mp ht).2
    subst t
    exact fun v => nomatch v
  have g := inside l oldF
  rw [List.append_nil] at g
  rcases parts g with f | ⟨e,t,u,_,a,b⟩
  · exact (from_inside f op).elim
  exact ⟨_,_,_,a,b⟩

open T
open SingleArbitrary1215 (rawPath)
open Cancel (steps_conv)

theorem failed (le : Enough m (2*h)) (bad : ¬Complete (input m (2*h))) :
    Rejects (body m (2*h)) (start m) := by
  intro a b z go result
  have f : Morph (@Body.fork 3) T.ap
      (fun d t => Parallel.Steps (interp (body m (2*h)) (SingleTrace.run a b z d)) t) :=
    ⟨fun i j => i.app j⟩
  have path := f.test (k := kRow) (g := gRow) (K := k) (G := ruleTerm m (2*h) 2)
    (rawPath go.1) (rawPath go.2) m
  have eq : Conv (ClosedTest m (2*h)) k :=
    (steps_conv path).symm.trans (steps_conv (rawPath result))
  have t := ((Conv.ap (Conv.ap eq (.refl name)) (.refl k)).trans (k_two name k))
  obtain ⟨l,u⟩ := Timed.measure (Head.expose_name t)
  apply bad
  apply (exactTest le).mpr
  refine backwards (j := 0) (i := l) (acts m (2*h) 2) ?_
  rw [startJob]
  exact u

/-- On a negative input, positive gain is possible only via literal K. -/
theorem onlyK (le : Enough m (2*h)) (bad : ¬Complete (input m (2*h))) (cl : closed p)
    (w : Path (body m (2*h)) (add (p ⋄ F) n) q) (z : SingleTrace.Neutral (some none) q r)
    (lt : r < n) : n = r+1 ∧ Path (body m (2*h)) p .k := by
  obtain ⟨e,_,_,v,a⟩ := probePass cl w z
  have l := delayLength a
  obtain ⟨b,f,_⟩ := allPasses (pureBlock _ _) (safe le.1 le.2 (failed le bad)) v a
  rw [List.length_replicate] at b f
  exact ⟨by omega,f (by omega)⟩

theorem netBound (le : Enough m (2*h)) (bad : ¬Complete (input m (2*h)))
    (v : Probe (body m (2*h)) n r) : n ≤ r+1 := by
  obtain ⟨_,_,cl,w,z⟩ := v
  by_cases a : r < n
  · exact Nat.le_of_eq (onlyK le bad cl w z a).1
  exact Nat.le_succ_of_le (Nat.le_of_not_gt a)

/-- K realizes gain one on every input. -/
theorem sharp (c : Row) : Probe c 1 0 :=
  ⟨.k,F,trivial,.more .k .done,.base⟩

/-- At every positive threshold, exceeding it is exactly the basis question. -/
theorem netIff (le : Enough m (2*h)) (pos : 1 ≤ j) :
    Beats (body m (2*h)) 1 j ↔ Complete (input m (2*h)) := by
  refine ⟨fun v => ?_,fun good => SingleNet.required good 1 j (Nat.le_refl 1)⟩
  obtain ⟨_,_,p,t⟩ := v
  apply Classical.byContradiction
  intro bad
  have b := netBound le bad p
  rw [Nat.one_mul] at t
  omega

theorem netAt (i : Nat) (pos : 1 ≤ j) : Beats (rowAt i) 1 j ↔ question i :=
  netIff (room i) pos

theorem netHalts (M : TM n alphabet) (xs : List Bool) (pos : 1 ≤ j) :
    Beats (rowAt (indexOf M xs)) 1 j ↔ ∃ b, Runs M xs b :=
  (netAt _ pos).trans (seriesHalts M xs)

theorem netUndecidable (pos : 1 ≤ j) (M : TM n alphabet)
    (ok : ∀ i, ∃ b, Runs M (Binary.inputBits (family i)) b ∧
      (b = true ↔ Beats (rowAt i) 1 j)) : False := by
  apply seriesUndecidable M
  intro i
  obtain ⟨b,u,v⟩ := ok i
  exact ⟨b,u,v.trans (netAt i pos)⟩

/-- The C056 threshold here is exactly two trailing blocks. -/
theorem twoTrailing (M : TM n alphabet)
    (ok : ∀ i, ∃ b, Runs M (Binary.inputBits (family i)) b ∧
      (b = true ↔ Beats (rowAt i) 1 2)) : False :=
  netUndecidable (by decide) M ok

theorem projectionAt (i : Nat) (d : Nat) (l : 2 ≤ d) :
    Represents (family i) (SingleDepth.target d) ↔ question i := by
  refine ⟨fun p => ?_,fun c => c _⟩
  apply (netAt i (Nat.le_refl 1)).mp
  exact ⟨d,0,SingleNet.bare p,by rw [Nat.one_mul]; omega⟩

theorem projectionUndecidable (d : Nat) (l : 2 ≤ d) (M : TM n alphabet)
    (ok : ∀ i, ∃ b, Runs M (Binary.inputBits (family i)) b ∧
      (b = true ↔ Represents (family i) (SingleDepth.target d))) : False := by
  apply seriesUndecidable M
  intro i
  obtain ⟨b,u,v⟩ := ok i
  exact ⟨b,u,v.trans (projectionAt i d l)⟩

theorem atZero (p : Probe (rowAt 0) n r) : n ≤ r+1 :=
  netBound (room 0) emptyIncomplete p

theorem atFortyTwo (j : Nat) : Beats (rowAt 42) 1 j :=
  SingleNet.required exampleComplete 1 j (Nat.le_refl _)

end FrontierResearch.Last1215

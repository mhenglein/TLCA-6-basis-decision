import FrontierResearch.SingleObserve

/-! There is no affine exception in arity three. Even without a
multiplicity promise, the open test characterizes the fixed-K problem. -/
namespace FrontierResearch.SingleUniform
open T SingleTrace SingleWire SingleStack SingleFour SinglePayload
open Consume (Tree)
open LastBlock (basis)
open SingleOpen (Exchange Composition)

def rejected (c : TriadRows.Row) : Bool :=
  lastOnly c || SingleGuard.guarded c || SingleGuard.passes c

theorem small (h : size c ≤ 3) : rejected c := by
  have h1 := positive c
  by_cases p : size c = 1
  · obtain ⟨i,rfl⟩ := one p
    exact take (f := rejected) rfl i
  by_cases q : size c = 2
  · obtain ⟨i,j,rfl⟩ := two q
    have e : each (fun a => each (fun b => rejected (.fork a b))) := by rfl
    exact take (take e i) j
  obtain ⟨i,j,l,rfl|rfl⟩ := three (c := c) (by omega)
  · have e : each (fun a => each (fun b => each (fun d => rejected (.fork (.fork a b) d)))) := by
      rfl
    exact take (take (take e i) j) l
  · have e : each (fun a => each (fun b => each (fun d => rejected (.fork a (.fork b d))))) := by
      rfl
    exact take (take (take e i) j) l

theorem total_hits (c : TriadRows.Row) : size c =
    hits none c + hits (some none) c + hits (some (some none)) c := by
  induction c with
  | leaf i => match i with
    | none | some none | some (some none) => rfl
  | fork p q x y =>
    simp only [size,hits,x,y]
    omega

theorem large (h : ¬ rejected c) : repeated c := by
  have a : 3 < size c := Nat.lt_of_not_ge (fun v => h (small v))
  rw [total_hits] at a
  by_cases p : 2 ≤ hits none c
  · exact ⟨_,p⟩
  by_cases q : 2 ≤ hits (some none) c
  · exact ⟨_,q⟩
  exact ⟨some (some none),by omega⟩

theorem raw {p : T 1} (e : Tree (basis c) p) :
    ∃ q, old q ∧ interp c q = wk p := by
  induction e with
  | name i =>
    match i with
    | none => exact ⟨F,(fun h => nomatch h),rfl⟩
  | @atom r mem =>
    rw [RankOpen.closed]
    exact from_built (.atom mem)
  | ap _ _ x y =>
    obtain ⟨a,o,e⟩ := x
    obtain ⟨b,v,t⟩ := y
    exact ⟨_,show old (a ⋄ b) from ⟨o,v⟩,by rw [interp,e,t]; rfl⟩

theorem test {p : T 2} (h : Old c p) (e : Conv (p ⬝ var none) a) :
    ∃ q, old q ∧ Conv (interp c (q ⋄ X)) a := by
  obtain ⟨p,t,rfl⟩ := h
  obtain ⟨q,o,r⟩ := raw t
  exact ⟨q,o,by rw [interp,r]; exact e⟩

theorem unguarded (t : SingleMarker.Kit c 1) : ¬ rejected c := by
  intro h
  obtain ⟨p,hp,d⟩ := test t.w.keep (t.w.identity _)
  have m : Path c (p ⋄ X) X := bare d
  simp only [rejected,Bool.or_eq_true] at h
  rcases h with (r|r)|r
  · exact preserve (tail_step r) m hp rfl
  · cases preserve (SingleGuard.outer_step r) m (.start hp) with
    | done g => exact g rfl
  let z := interp c F
  have hz : Old c z := ⟨_,Tree.name (d := 1) none,rfl⟩
  obtain ⟨a,o,v⟩ := test (old_ap (old_ap t.hb hz) hz) (t.compose z z _)
  obtain ⟨q,s,w⟩ := unary v
  obtain ⟨j,u,l⟩ := unary w
  have b : loose (a ⋄ X) := .inr ⟨arg_loose (.inl (old_protected o)),.inr rfl⟩
  have f := preserve (SingleGuard.maintain r) s b
  rcases (f.resolve_left (by intro e; cases e)).2 with y | rfl
  · have g := preserve protected_step u y
    exact preserve protected_step (bare l) (g.resolve_left (by intro e; cases e)).2 rfl
  · cases fixed u rfl

theorem two_tests (c : TriadRows.Row) :
    Complete (basis c) ↔ Exchange c ∧ Composition c := by
  refine ⟨SingleOpen.required,fun e => ?_⟩
  obtain ⟨w⟩ := SingleOpen.build e.1 e.2 1
  exact (SingleOpen.criterion (large (unguarded w))).mpr e

theorem one_test (c : TriadRows.Row) :
    Complete (basis c) ↔ SingleTest.Test c :=
  ⟨fun h => SingleTest.from_linear (h _),
    fun t => (two_tests c).mpr (SingleTest.open_tests t)⟩

theorem closed (c : TriadRows.Row) :
    Complete (basis c) ↔ Represents (basis c) SingleTest.linear :=
  ⟨fun h => h _,fun t => (one_test c).mpr (SingleTest.from_linear t)⟩

theorem trace (c : TriadRows.Row) :
    Complete (basis c) ↔ SingleObserve.Witness c :=
  (one_test c).trans SingleObserve.trace_iff

end FrontierResearch.SingleUniform

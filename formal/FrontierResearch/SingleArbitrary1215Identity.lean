import FrontierResearch.SingleArbitrary1215Separate

/-! Identity alone already characterizes all members of the constructed
family. Some other pairs represent identity without being bases. -/
namespace FrontierResearch.SingleArbitrary1215
open Diagonal (CL)
open TriadRows (Row kr gr hole)
open RankMachine (tag choice)
open LastBlock (basis)

open SingleTrace T
variable {m : CL} {c : Row}

def idTerm : T 0 := lam (var none)

theorem returnsOfIdentity (h : Represents (basis c) idTerm) : Returns c := by
  obtain ⟨t,built,eq⟩ := h
  obtain ⟨p,hp,e⟩ := from_built built
  have v := Cancel.conv_substitute eq (n := 2) Empty.elim
  rw [← e] at v
  have a : Conv (interp c (p ⋄ X)) (var none) :=
    (v.ap (.refl (var (n := 2) none))).trans
      (Conv.beta (m := 0) (var none) (var (n := 2) none) Empty.elim)
  exact ⟨p,hp,bare a⟩

theorem testSub (σ : V i → T j) :
    sub σ (test T.ap k (ruleTerm m i) m) = test T.ap k (ruleTerm m j) m := by
  have r : Compatible (@T.ap i) (@T.ap j) (fun a b => sub σ a = b) := by
    constructor
    intro x y s t v w
    rw [sub,v,w]
  have h : sub σ (ruleTerm m i) = ruleTerm m j := by
    refine (Parallel.sub_sub (m := 0) (Rule.term ⟨3,body m⟩) Empty.elim σ).trans ?_
    exact congrArg (fun f : V 0 → T j => sub f (Rule.term ⟨3,body m⟩))
      (funext (fun e => Empty.elim e))
  exact r.test (k := k) (K := k) rfl h m

/-- The test is closed. Its characterization holds also at context size zero. -/
theorem testIff (m : CL) (i : Nat) :
    Conv (test T.ap k (ruleTerm m i) m) k ↔ Complete (input m) := by
  constructor
  · intro h
    have v := Cancel.conv_substitute h (fun _ => (k : T 3))
    rw [testSub] at v
    exact sufficesTest v
  · intro h
    have v := Cancel.conv_substitute (forced h) (fun _ => (k : T i))
    rw [testSub] at v
    exact v

theorem completeOfReturn (h : Returns (body m)) : Complete (input m) :=
  (testIff m 2).mp (forcedByReturn h)

theorem returnsIff (m : CL) : Returns (body m) ↔ Complete (input m) :=
  ⟨completeOfReturn, SingleTrace.identity⟩

theorem identityIff (m : CL) : Represents (input m) idTerm ↔ Complete (input m) :=
  ⟨fun h => completeOfReturn (returnsOfIdentity h), fun h => h idTerm⟩

/-- The restriction to the image of the reduction matters. -/
def other : Row := .fork (.fork kr hole) (.fork gr gr)
theorem otherPromise : promise other := ⟨rfl,rfl,Nat.le_refl _⟩

theorem otherIdentity : Represents (basis other) idTerm := by
  have hk : Built (basis other) k := .atom (r := K) (by simp [basis])
  have ha : Built (basis other) (Rule.term ⟨3,other⟩) := .atom (List.Mem.head _)
  refine ⟨_,.ap (.ap ha hk) hk,?_⟩
  have x := Conv.beta (m := 0) (lam (lam other.term)) (k : T 0) Empty.elim
  have y := Conv.beta (m := 1) (lam other.term) (k : T 0) (cons k Empty.elim)
  exact ((x.ap (.refl k)).trans y).trans (.lam (k_two (var (n := 1) none) (k ⬝ k)))

theorem otherIncomplete : ¬ Complete (basis other) := by
  intro h
  obtain ⟨e,b⟩ := (SingleUniform.two_tests other).mp h
  obtain ⟨u⟩ := SingleOpen.build e b 1
  exact SingleUniform.unguarded u rfl

end FrontierResearch.SingleArbitrary1215

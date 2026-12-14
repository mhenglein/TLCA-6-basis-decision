import FrontierResearch.SingleStaged

/-! Three depth-two programs for single extra slots and a terminal square. -/
namespace FrontierResearch.SingleFourWitness
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleTail (Form row)
open SingleShape (dot)
open SingleStaged (Kit pad value)
open LastBlock (basis)
abbrev sq := Body.fork dot dot
abbrev K := Raw.k
abbrev U := Raw.u

def front : Form := ⟨true,[dot],[],sq,[]⟩
def back : Form := ⟨false,[dot],[],sq,[]⟩
def inner : Form := ⟨true,[],[dot],sq,[]⟩

def pair (a b : Raw) := U ⋄ a ⋄ (K ⋄ b)
def rev (a b : Raw) := U ⋄ (K ⋄ b) ⋄ a
def short (a b : Raw) := U ⋄ (K ⋄ a) ⋄ b

def first : Kit (row front) :=
  ⟨pair,fun a b x => SingleMachine.check _ 9 _ _ (by rfl)⟩

def second : Kit (row back) :=
  ⟨rev,fun a b x => SingleMachine.check _ 9 _ _ (by rfl)⟩

def third : Kit (row inner) := by
  refine ⟨short, fun a b x => ?_⟩
  have u : Step (row inner) (short a b ⋄ x) (b ⋄ (K ⋄ a ⋄ x ⋄ x) ⋄ (x ⋄ x)) := .u
  have v : Step (row inner) (K ⋄ a ⋄ x ⋄ x) (a ⋄ x) := .left .k
  exact (SingleLive.equation u).trans
    (SingleMachine.push (SingleMachine.arg b (SingleLive.equation v)) _)

def A (v : Raw) := U ⋄ (K ⋄ v) ⋄ (U ⋄ K)
def B (v : Raw) := U ⋄ (U ⋄ (K ⋄ K)) ⋄ (K ⋄ v)
def C := short (U ⋄ (K ⋄ (K ⋄ pad 8 K)))
  (short (U ⋄ (K ⋄ (K ⋄ (K ⋄ pad 4 K)))) (U ⋄ (K ⋄ (K ⋄ (K ⋄ pad 3 K)))))

def stagesA := List.replicate 9 K ++ [U,K,U ⋄ A (pad 15 K)]
def stagesB := List.replicate 9 K ++ [U ⋄ (U ⋄ B (pad 11 K) ⋄ (K ⋄ pad 4 K))]
def stagesC := List.replicate 6 K ++ [U,U ⋄ (K ⋄ C)]
def handle := rev (U ⋄ (K ⋄ (U ⋄ K ⋄ K))) U

set_option maxRecDepth 2048 in
theorem frontYes : Complete (basis (row front)) := by
  apply SingleStaged.complete front (.inl rfl) rfl first (U ⋄ K) (A (pad 5 K)) stagesA
  · rfl
  · exact SingleMachine.check _ 98 _ _ (by rfl)
  exact SingleMachine.check _ 79 _ _ (by rfl)

set_option maxRecDepth 4096 in
theorem backYes : Complete (basis (row back)) := by
  apply SingleStaged.complete back (.inr (by intro e;cases e)) rfl second
    handle (B (pad 4 K)) stagesB
  · rfl
  · exact SingleMachine.check _ 232 _ _ (by rfl)
  exact SingleMachine.check _ 106 _ _ (by rfl)

set_option maxRecDepth 8192 in
theorem innerYes : Complete (basis (row inner)) := by
  apply SingleStaged.complete inner (.inl rfl) rfl third
    (U ⋄ K ⋄ U) (U ⋄ (K ⋄ pad 6 K)) stagesC
  · rfl
  · exact SingleMachine.check _ 407 _ _ (by rfl)
  exact SingleMachine.check _ 222 _ _ (by rfl)

end FrontierResearch.SingleFourWitness

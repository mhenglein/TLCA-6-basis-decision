import FrontierResearch.SingleFourWitness
import FrontierResearch.SingleReuse

/-! All remaining four-copy shapes with at most one extra position. -/
namespace FrontierResearch.SingleFourthCases
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleShape SingleDecision
open TriadRows (Row kr gr hole)
open LastBlock (basis last feed)
open SingleFourWitness (sq front back inner)
open SingleTail (row)
open SingleThree (tight pair)
variable {c : Row} {s t : Block}

abbrev leftTriple := row ⟨true,[],[],.fork sq dot,[]⟩
abbrev rightTriple := row ⟨true,[],[],.fork dot sq,[]⟩

def Extra (c : Row) : Prop :=
  c = row front ∨ c = row back ∨ c = row inner ∨ c = leftTriple ∨
    (c = rightTriple ∧ Complete (basis rightTriple))

theorem enough (h : Extra c) : Complete (basis c) := by
  rcases h with rfl|rfl|rfl|rfl|⟨rfl,v⟩
  · exact SingleFourWitness.frontYes
  · exact SingleFourWitness.backYes
  · exact SingleFourWitness.innerYes
  · exact SingleReuse.triple
  exact v

theorem duo (h : copies (last s) + copies (last t) = 3) :
    (s=dot ∧ t=sq) ∨ (s=sq ∧ t=dot) := by
  have a := positive_count s
  have b := positive_count t
  by_cases k : copies (last s) = 1
  · exact .inl ⟨small_block (by omega),pair (by omega)⟩
  exact .inr ⟨pair (by omega),small_block (by omega)⟩

theorem triple (h : copies (last s) = 3) :
    s=.fork dot sq ∨ s=.fork sq dot := by
  cases s with
  | leaf => change 1=3 at h;cases h
  | fork x y =>
    rcases duo (s:=x) (t:=y) h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl rfl
    exact .inr rfl

theorem pCase {i : Bool}
    (count : copies (nest i [s] [dot] [t]) = 4)
    (h : Complete (basis (nest i [s] [dot] [t]))) :
    Extra (nest i [s] [dot] [t]) := by
  have d : copies (last s) + copies (last t) = 3 := by
    cases i <;> change 0+copies (last s)+(0+1)+copies (last t)=4 at count <;> omega
  rcases duo d with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases i
    · exact .inr (.inl rfl)
    exact .inl rfl
  cases i <;> exact (SinglePath.weight (by decide) h).elim

theorem qCase
    (count : copies (nest true [] [s,dot] [t]) = 4)
    (h : Complete (basis (nest true [] [s,dot] [t]))) :
    Extra (nest true [] [s,dot] [t]) := by
  change 0+(0+copies (last s)+1)+copies (last t)=4 at count
  rcases duo (s:=s) (t:=t) (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inr (.inr (.inl rfl))
  exact (SinglePath.weight (by decide) h).elim

theorem rCase
    (count : copies (nest true [] [dot] [s,t]) = 4)
    (h : Complete (basis (nest true [] [dot] [s,t]))) : False := by
  change 0+(0+1)+copies (last s)+copies (last t)=4 at count
  rcases duo (s:=s) (t:=t) (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact SingleTimeTest.exclude (by decide) h
  exact SinglePath.weight (by decide) h

theorem endCase
    (count : copies (nest true [] [dot] [t]) = 4)
    (h : Complete (basis (nest true [] [dot] [t]))) :
    Extra (nest true [] [dot] [t]) := by
  change 0+(0+1)+copies (last t)=4 at count
  rcases triple (s:=t) (by omega) with rfl|rfl
  · exact .inr (.inr (.inr (.inr ⟨rfl,h⟩)))
  exact .inr (.inr (.inr (.inl rfl)))

end FrontierResearch.SingleFourthCases

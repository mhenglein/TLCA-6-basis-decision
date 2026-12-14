import FrontierResearch.SingleSection

/-! A syntactic exclusion for arbitrary concatenations of sections. Any coefficient used by a section may be copied to the first trailing slot. Subsequent trailing slots are unrestricted one-variable trees. -/
namespace FrontierResearch.SingleSections
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleShape (Block dot)
open TriadRows (kr gr hole)
open SingleWord (render tree write fill)
open SingleSection
open SingleResolve (Frame)
open SingleReturn (To Kind)
open LastBlock (basis)

def block (d : Block) := render Body.fork kr d

inductive Chain : Row → List Block → Prop
  | start : Chain hole []
  | step : Chain t l → (h : Block) → (w : Part) → (d : Block) →
      Chain (.fork (fold Body.fork (block h) t w) (render Body.fork (block h) d)) (h :: l)
  | add : Chain t l → (d : Block) → Chain (.fork t (block d)) l

theorem readBlock (a b z : Raw) (d : Block) :
    run a b z (block d) = tree a d := SingleWord.readTree _ _ _ _

theorem erase (e : Chain t l) (a b z : Raw) : run a b z t = run a .k z t := by
  induction e with
  | start => rfl
  | step _ _ _ _ ih =>
    rw [run,run,read,read,readTree,readTree,readBlock,readBlock,ih]
  | add _ _ ih => rw [run,run,ih,readBlock,readBlock]

theorem chain (s : Frame) (g : SingleShelter.Two s)
    (e : Chain t l) (o : old a) (v : SingleSeen.Shows s.c (run a .k X t) n)
    (k : SingleResolve.Shorter s.c n) :
    Every (fun p => Kind s.c p) (fill a l) ∧ ∀ z, To s.c (run a .k z t) z := by
  induction e with
  | start => exact ⟨nil _,fun _ => SingleReturn.refl _ _⟩
  | step _ h w d ih =>
    rw [run,read,readTree,readBlock] at v
    have u := SingleWord.plain o h
    obtain ⟨hh,r⟩ := sectionStep s g v u k
    have m := ih (take v (.ap (stored u (.ap (.plain u) .source) w)
      (.plain (SingleWord.plain u d))))
    refine ⟨push hh m.1,fun z => ?_⟩
    rw [run,read,readTree,readBlock]
    exact SingleReturn.after (r _) (m.2 _)
  | add _ d ih =>
    rw [run,readBlock] at v
    have m := ih (take v (.ap .source (.plain (SingleWord.plain o d))))
    refine ⟨m.1,fun z => ?_⟩
    rw [run]
    exact SingleReturn.arg (m.2 _) _

def rule (p q : Block) (ps : List Block) (t : Row) (h : Block) (ts : List Block) :=
  write (.fork (.fork (write gr (p :: q :: ps)) t) (block h)) ts

def frame (p q : Block) (ps : List Block) (t : Row) (e : Chain t l)
    (h : Block) (ts : List Block) : Frame where
  c := rule p q ps t h ts
  before a := fill a (p :: q :: ps)
  after a := fill a ts
  first a := tree a h
  middle a z := run a .k z t
  leading u := SingleWord.oldFill u _
  firstOld u := SingleWord.plain u _
  trailing u := SingleWord.oldFill u _
  heads a z := by
    obtain ⟨f,f1⟩ := SingleWord.rooted a p
    obtain ⟨g,g1⟩ := SingleWord.rooted a q
    refine ⟨f,g,fill a ps ++ run a .k z t :: tree a h :: fill a ts,?_⟩
    rw [← f1,← g1];rfl
  move a b z := by
    have m := Step.u (c := rule p q ps t h ts) (a := a) (b := b) (z := z)
    rw [rule,SingleWord.readList,run,run,SingleWord.readList,readBlock,erase e] at m
    exact m

theorem two (p q : Block) (ps : List Block) (t : Row) (e : Chain t l)
    (h : Block) (ts : List Block) : SingleShelter.Two (frame p q ps t e h ts) := by
  intro a z x y r
  exact ⟨_,_,fill x ps,_,_,fill y ps,rfl,rfl,paired r p,paired r q⟩

theorem denied (p q : Block) (ps : List Block) (t : Row) (e : Chain t l)
    (h : Block) (v : h ∈ l) (ts : List Block) :
    ¬ Represents (basis (rule p q ps t h ts)) SingleReturn.turn := by
  apply SingleResolve.denied (frame p q ps t e h ts)
  intro a o n m k
  obtain ⟨f,g⟩ := chain _ (two p q ps t e h ts) e o m k
  exact ⟨f (tree a h) (List.mem_map_of_mem v),g⟩

theorem blocked (p q : Block) (ps : List Block) (t : Row) (e : Chain t l)
    (h : Block) (v : h ∈ l) (ts : List Block) :
    ¬ Complete (basis (rule p q ps t h ts)) := fun g => denied p q ps t e h v ts (g _)

end FrontierResearch.SingleSections

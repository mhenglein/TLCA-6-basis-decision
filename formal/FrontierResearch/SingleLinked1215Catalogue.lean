import FrontierResearch.SingleLinked1215Sharp

/-! Nine retracts in each order and the four exceptional trees.
This procedure checks syntax only. Its correctness uses the unbounded proof. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open LastBlock (basis feed last)
open TriadRows (Row)
open SingleShape (Block dot letter once word)
open SingleDecision (copies positive_count small_block)
open SingleFourWitness (sq)

def splits : List (List Block × List Block × Block) := [
  ([],[],.fork dot sq), ([],[],.fork sq dot),
  ([dot],[],sq), ([sq],[],dot), ([],[dot],sq), ([],[sq],dot),
  ([dot,dot],[],dot), ([dot],[dot],dot), ([],[dot,dot],dot)]

def sizeBlocks : List Block → Nat
  | [] => 0
  | x::xs => copies (last x) + sizeBlocks xs

theorem feedCount (c : Row) (ps : List Block) :
    copies (feed c ps) = copies c + sizeBlocks ps := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => rw [feed,ih,copies,sizeBlocks];omega

theorem blockNil {ps : List Block} (h : sizeBlocks ps = 0) : ps=[] := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    have := positive_count p
    rw [sizeBlocks] at h
    apply False.elim;omega

theorem splitFour {i : Bool} {ps qs : List Block} {r : Block}
    (h : copies (SingleRetract.row i ps qs r)=4) :
    sizeBlocks ps+sizeBlocks qs+copies (last r)=3 := by
  unfold SingleRetract.row SingleShape.nest at h
  rw [feed,SingleShape.feed_append,SingleShape.feed_append] at h
  simp only [copies,feed,feedCount] at h
  have hz (d : Bool) : copies (letter d) = 0 := by cases d <;> rfl
  rw [hz,hz] at h
  change _ + (_ + 1) = 4 at h
  omega

theorem twiceBlocks {ps : List Block} (h : sizeBlocks ps = 2) :
    ps=[dot,dot] ∨ ps=[sq] := by
  cases ps with
  | nil => cases h
  | cons p ps =>
    have hp := positive_count p
    rw [sizeBlocks] at h
    cases ps with
    | nil =>
      rw [sizeBlocks] at h
      exact .inr (by rw [SingleThree.pair (p:=p) (by omega)])
    | cons q qs =>
      have hq := positive_count q
      rw [sizeBlocks] at h
      rw [blockNil (ps:=qs) (by omega),small_block (p:=p) (by omega),
        small_block (p:=q) (by omega)]
      exact .inl rfl

theorem oneBlock {ps : List Block} (h : sizeBlocks ps=1) : ps=[dot] := by
  cases ps with
  | nil => cases h
  | cons p ps =>
    have hp := positive_count p
    rw [sizeBlocks] at h
    rw [blockNil (ps:=ps) (by omega), small_block (p:=p) (by omega)]

theorem coversSplits {ps qs : List Block} {r : Block}
    (h : sizeBlocks ps+sizeBlocks qs+copies (last r)=3) : (ps,qs,r) ∈ splits := by
  have h₀ := positive_count r
  by_cases big : copies (last r)=3
  · rw [blockNil (ps:=ps) (by omega),blockNil (ps:=qs) (by omega)]
    rcases SingleFourthCases.triple big with rfl|rfl <;> simp [splits]
  by_cases two : copies (last r)=2
  · rw [SingleThree.pair two]
    by_cases p : sizeBlocks ps=0
    · rw [blockNil p,oneBlock (ps:=qs) (by omega)]
      simp [splits,sq]
    rw [oneBlock (ps:=ps) (by omega),blockNil (ps:=qs) (by omega)]
    simp [splits,sq]
  rw [small_block (p:=r) (by omega)]
  by_cases p : sizeBlocks ps=0
  · rw [blockNil p]
    rcases twiceBlocks (ps:=qs) (by omega) with rfl|rfl <;> simp [splits]
  by_cases q : sizeBlocks qs=0
  · rw [blockNil q]
    rcases twiceBlocks (ps:=ps) (by omega) with rfl|rfl <;> simp [splits]
  rw [oneBlock (ps:=ps) (by omega),oneBlock (ps:=qs) (by omega)]
  simp [splits]


def retracts (i : Bool) : List Row :=
  splits.map fun s => SingleRetract.row i s.1 s.2.1 s.2.2

def fourList : List Row :=
  retracts false ++ retracts true ++
  [SingleTail.row SingleFourWitness.front,SingleTail.row SingleFourWitness.back,
    SingleTail.row SingleFourWitness.inner,SingleFourthCases.leftTriple]

theorem inRetracts {i : Bool} {ps qs : List Block} {r : Block}
    (count : copies (SingleRetract.row i ps qs r)=4) :
    SingleRetract.row i ps qs r ∈ retracts i :=
  List.mem_map.mpr ⟨(ps,qs,r),coversSplits (splitFour count),rfl⟩

theorem listedRetract {c : Row} (i : Bool) (h : c ∈ retracts i) : Complete (basis c) := by
  obtain ⟨⟨ps,qs,r⟩,_,rfl⟩ := List.mem_map.mp h
  exact SingleRetract.complete _ _ _ _

theorem listedComplete {c : Row} (h : c ∈ fourList) : Complete (basis c) := by
  simp only [fourList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h|h)|rfl|rfl|rfl|rfl
  · exact listedRetract false h
  · exact listedRetract true h
  · exact SingleFourWitness.frontYes
  · exact SingleFourWitness.backYes
  · exact SingleFourWitness.innerYes
  exact SingleReuse.triple

theorem catalogue {c : Row} (o : once c) (h : copies c=4) :
    Complete (basis c) ↔ c ∈ fourList := by
  refine ⟨fun u => ?_,listedComplete⟩
  simp only [fourList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  rcases (four o h).mp u with ⟨i,_,_,_,rfl⟩|d
  · cases i
    · exact .inl (.inl (inRetracts h))
    exact .inl (.inr (inRetracts h))
  exact .inr d

def equalRow : DecidableEq Row
  | .leaf a,.leaf b => if e : a=b then isTrue (by rw [e])
    else isFalse (fun h => e (by injection h))
  | .leaf _,.fork _ _ | .fork _ _,.leaf _ => isFalse (by intro h;cases h)
  | .fork a b,.fork x y =>
    match equalRow a x, equalRow b y with
    | .isTrue l,.isTrue r => isTrue (by rw [l,r])
    | .isFalse l,_ => isFalse (fun h => l (by injection h))
    | _,.isFalse r => isFalse (fun h => r (by injection h))

local instance : DecidableEq Row := equalRow

def acceptsFour (c : Row) : Bool := decide (c ∈ fourList)

theorem decideFour {c : Row} (o : once c) (h : copies c=4) :
    acceptsFour c = true ↔ Complete (basis c) := by
  rw [catalogue o h]
  exact decide_eq_true_iff

theorem listCount : fourList.length = 22 ∧ fourList.Nodup := by decide


def fourInput (c : Row) : Bool :=
  decide (word c = [true,false] ∨ word c = [false,true]) && decide (copies c = 4)

theorem fourInputIff {c : Row} : fourInput c = true ↔ once c ∧ copies c = 4 := by
  simp only [fourInput,Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨h|h,l⟩
    · exact ⟨⟨true,h⟩,l⟩
    exact ⟨⟨false,h⟩,l⟩
  rintro ⟨⟨i,h⟩,l⟩
  cases i
  · exact ⟨.inr h,l⟩
  exact ⟨.inl h,l⟩

theorem listedExactly {c : Row} :
    c ∈ fourList ↔ once c ∧ copies c=4 ∧ Complete (basis c) := by
  have valid : fourList.all fourInput = true := by decide
  constructor
  · intro h
    obtain ⟨o,w⟩ := fourInputIff.mp (List.all_eq_true.mp valid _ h)
    exact ⟨o,w,listedComplete h⟩
  rintro ⟨o,w,g⟩
  exact (catalogue o w).mp g

theorem tripleControl :
    fourInput SingleFourthCases.leftTriple = true ∧ fourInput rule = true ∧
    acceptsFour SingleFourthCases.leftTriple = true ∧ acceptsFour rule = false := by decide

end FrontierResearch.SingleLinked1215

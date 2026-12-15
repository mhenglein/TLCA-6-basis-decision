import FrontierResearch.SingleLinked1215Rank
import FrontierResearch.SingleMachine

/-! A rank-two live operator can pass a different live term at gain one.
The returned input is the square-return control, hence cannot give a
positive linked pair. All head equations use the grouped rule. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

open SingleArity renaming trans → chase
open SingleYield (ap)
open SingleMachine (term steps)

theorem separate (h : Shrink rule p (a ⋄ b)) :
    ∃ v w, Path rule p (v ⋄ w) ∧ Shrink rule v a ∧ Shrink rule w b := by
  generalize eq : a ⋄ b=q at h
  induction h with
  | k | u | name => cases eq
  | pair f g => cases eq;exact ⟨_,_,.done,f,g⟩
  | step s _ ih =>
    obtain ⟨_,_,v,f,g⟩ := ih eq
    exact ⟨_,_,.more s v,f,g⟩

theorem toK (h : Shrink rule p .k) : Path rule p .k := by
  generalize eq : Raw.k=q at h
  induction h with
  | k => exact .done
  | pair | u | name => cases eq
  | step s _ ih => exact .more s (ih eq)

theorem toU (h : Shrink rule p .u) : Path rule p .u := by
  generalize eq : Raw.u=q at h
  induction h with
  | u => exact .done
  | pair | k | name => cases eq
  | step s _ ih => exact .more s (ih eq)

/-- Expand a preliminary contraction in a successful test for K. -/
theorem expandStep (s : Step rule q v) (g : Shrink rule p q) :
    ∃ w, Path rule p w ∧ Shrink rule w v := by
  induction s generalizing p with
  | left s ih =>
    obtain ⟨_,_,f,a,b⟩ := separate g
    obtain ⟨_,r,h⟩ := ih a
    exact ⟨_,chase f (ap r _),.pair h b⟩
  | k =>
    obtain ⟨_,_,f,a,_⟩ := separate g
    obtain ⟨_,_,r,h,l⟩ := separate a
    exact ⟨_,chase f (chase (ap (chase r (ap (toK h) _)) _) (.more .k .done)),l⟩
  | u =>
    obtain ⟨_,_,f,l,z⟩ := separate g
    obtain ⟨_,_,r,h,b⟩ := separate l
    obtain ⟨_,_,j,root,a⟩ := separate h
    have v := chase r (ap (chase j (ap (toU root) _)) _)
    exact ⟨_,chase f (chase (ap v _) (.more fire .done)),row rule a b z⟩

theorem expandPath (s : Path rule q v) (g : Shrink rule p q) :
    ∃ w, Path rule p w ∧ Shrink rule w v := by
  induction s generalizing p with
  | done => exact ⟨_,.done,g⟩
  | more s _ ih =>
    obtain ⟨_,u,v⟩ := expandStep s g
    obtain ⟨_,w,x⟩ := ih v
    exact ⟨_,chase u w,x⟩

theorem expandK (s : Path rule q .k) (g : Shrink rule p q) : Path rule p .k := by
  obtain ⟨_,l,h⟩ := expandPath s g
  exact chase l (toK h)

theorem atK (h : Path rule p .k) (x y : Raw) (e : List Raw) :
    ∃ i, Pass rule p x (y::e) e i := by
  generalize eq : Raw.k=q at h
  induction h with
  | done => cases eq;exact ⟨_,.k⟩
  | more s _ ih =>
    obtain ⟨_,v⟩ := ih eq
    exact ⟨_,.step s v⟩

theorem checkHead (k : Nat) (h : term (steps rule k (p,[])) = q) :
    Path rule p q := by
  subst q
  exact SingleMachine.reach rule k (p,[])

abbrev K := Raw.k
abbrev U := Raw.u

def caps : Nat → Raw → Raw
  | 0, p => p
  | n+1, p => K ⋄ caps n p

def box (v w : Raw) := U ⋄ v ⋄ w
def firstCell := box K (caps 1 K)
def secondCell := box K firstCell
def mapper := box secondCell firstCell
def table4 := box
  (box (U ⋄ caps 2 K)
    (box (U ⋄ caps 18 K)
      (box (U ⋄ caps 2 K) (U ⋄ caps 2 K))))
  (U ⋄ caps 3 X)
def seed := box K (box mapper table4)
def testWord := K ⋄ box (U ⋄ F) (box (K ⋄ (U ⋄ F)) (U ⋄ (U ⋄ F)))
def sender := box (U ⋄ (K ⋄ testWord)) (U ⋄ caps 2 X)

set_option maxRecDepth 4096 in
theorem readSeed : Path rule (table4 ⋄ (mapper ⋄ (K ⋄ seed))) K :=
  checkHead 211 (by rfl)

set_option maxRecDepth 4096 in
theorem readWord : Path rule (seed ⋄ testWord) (K ⋄ K) :=
  checkHead 160 (by rfl)

set_option maxRecDepth 2048 in
theorem readEnd : Path rule (seed ⋄ caps 7 K) X :=
  checkHead 111 (by rfl)

theorem readSender : Path rule (sender ⋄ (K ⋄ K)) X :=
  checkHead 24 (by rfl)

theorem seedFront (h : Path rule z seed) :
    Path rule (table4 ⋄ (mapper ⋄ (K ⋄ z))) K :=
  expandK readSeed (.pair (same _ _) (.pair (same _ _) (.pair .k (pack h))))

theorem seedReturns (h : Path rule z seed) : Path rule (seed ⋄ z) z :=
  .more fire (.more (.left fire)
    (chase (ap (ap (seedFront h) _) _) (.more .k (.more .k .done))))

theorem seedPass (h : Path rule z seed) (e : List Raw) :
    ∃ n, Pass rule seed z e e n := by
  obtain ⟨_,f⟩ := atK (seedFront h) (R (K ⋄ z)) (R z) e
  have g : ∃ i, Pass rule (box mapper table4) (K ⋄ z) (R z::e) (Q (K ⋄ z)::e) i :=
    ⟨_,.two (.right f (.left .here))⟩
  obtain ⟨_,v⟩ := g
  exact ⟨_,.two (.left (.right v (.right .k .here)))⟩

theorem againSeed (h : Path rule p seed) (g : Path rule z seed) :
    Path rule (p ⋄ z) seed := chase (ap h z) (chase (seedReturns g) g)

theorem priorPass (d : Path rule p seed) (h : Path rule z seed) (e : List Raw) :
    ∃ i, Pass rule p z e e i := by
  obtain ⟨_,v⟩ := seedPass h e
  clear h
  generalize eq : seed=q at d v
  induction d with
  | done => exact ⟨_,v⟩
  | more s _ ih =>
    obtain ⟨_,u⟩ := ih eq v
    exact ⟨_,.step s u⟩

theorem reward (h : Path rule z seed) (a b : Raw) (e : List Raw) :
    ∃ i, Walk rule a b z tri thd e e i := by
  obtain ⟨_,x⟩ := priorPass h (againSeed h h) e
  obtain ⟨_,y⟩ := priorPass h h e
  exact ⟨_,.right x (.right y .here)⟩

theorem sendFront (w : Raw) : Path rule (U ⋄ (K ⋄ testWord) ⋄ seed ⋄ w) K := by
  refine .more fire ?_
  apply expandK (q:=seed ⋄ testWord ⋄ R w)
  · exact chase (ap readWord _) (.more .k .done)
  exact .pair (.pair (same _ _) (.step .k (same _ _))) (same _ _)

theorem sendPass (e : List Raw) :
    ∃ i, Pass rule sender seed (F::e) e i := by
  let w := caps 2 X ⋄ R seed
  obtain ⟨_,k⟩ := atK (sendFront w) (R (R seed)) F e
  have g : Path rule (R seed) seed := againSeed .done (againSeed .done .done)
  obtain ⟨_,u⟩ := reward g (caps 2 X) (U ⋄ (K ⋄ testWord) ⋄ seed) e
  obtain ⟨_,v⟩ := reward .done (U ⋄ (K ⋄ testWord)) (U ⋄ caps 2 X) e
  exact ⟨_,.two (.right (.two (.right k u)) v)⟩

theorem liveFrom (f : old z) (h : Path rule (p ⋄ z) X) : ∃ i, On rule p [z] i := by
  obtain ⟨_,u⟩ := source (r:=[]) h
  rcases parts u with a|⟨_,_,_,_,_,w⟩
  · exact ⟨_,a⟩
  exact (from_inside w f).elim

theorem wordRank (d : Int) : Rank testWord d := by
  have y : ∀ k : Int, Rank (U ⋄ F) k :=
    fun k => .up (.u (plainF (d:=k-1))) (by omega)
  have aux : ∀ k : Int, Rank (box (K ⋄ (U ⋄ F)) (U ⋄ (U ⋄ F))) k :=
    fun k => .app (.u (.up (.k (y (k-1))) (by omega))) (.u (y k))
  have g : Rank (box (U ⋄ F) (box (K ⋄ (U ⋄ F)) (U ⋄ (U ⋄ F)))) (d-1) :=
    .app (.u (y (d-1))) (aux _)
  exact .up (.k g) (by omega)

theorem senderRank : Rank sender 2 :=
  .app (.u (.u (.k (wordRank 0)))) (.u (.k (.k plainX)))

/-- Rank on the operator does not preclude a maximal passage,
even with both the operator and the selected input live. -/
theorem liveMaximum :
    Rank sender 2 ∧ Live rule sender ∧
    (∃ i m, Pass rule sender seed [F,caps 7 K] [caps 7 K] i ∧ On rule seed [caps 7 K] m) ∧
    (∀ {e s r i j}, Pass rule seed (Q seed) e s i → Pass rule seed seed s r j →
      e.length ≤ r.length) := by
  obtain ⟨_,a⟩ := liveFrom (z:=K ⋄ K) ⟨trivial,trivial⟩ readSender
  obtain ⟨_,b⟩ := liveFrom (z:=caps 7 K) (by repeat constructor) readEnd
  obtain ⟨_,v⟩ := sendPass [caps 7 K]
  exact ⟨senderRank,⟨_,_,a⟩,⟨_,_,v,b⟩,fun h g => returns (seedReturns .done) h g⟩

end FrontierResearch.SingleLinked1215

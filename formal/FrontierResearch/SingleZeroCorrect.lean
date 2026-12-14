import FrontierResearch.SingleZeroFlow

/-! Two consecutive one-trigger increments allow a stage sequence to remove any given finite list, even with arbitrary terms in its entries. -/
namespace FrontierResearch.SingleZeroCorrect
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordList (Good)
open SingleOneLoad (C)
open SingleBlankBase (Data eval)
open SingleSeries (old_pad)
open SingleLength (Added merge)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleZeroFlow (Can)
open SingleWordPhase (sum congruence)
open SingleBlankPeel (small phase arg oldArg)
variable {A : T 1 → T 1}

def More (A : T 1 → T 1) (q : Nat) :=
  ∀ {x y i}, Added (A x) i y → 1 ≤ i → Added x (i+q) y

def Undo (A : T 1 → T 1) (n : Nat) :=
  ∀ {x y}, Added (A x) n y → Conv y x

theorem pair (d : Data s) (h : j ≤ 1) :
    ∃ A, Can s A ∧ More A (small d+j) := by
  let p := arg d j (n := 1)
  have a : Good s (SingleBlankChoice.fixed s p) := old_pad _ (oldArg d j 0)
  have v := SingleZeroFlow.join (SingleZeroFlow.stage s) (SingleZeroFlow.partialU a)
  refine ⟨phase s p,⟨_,v⟩,?_⟩
  intro x y i v r
  cases i with
  | zero => contradiction
  | succ i =>
    obtain ⟨z,b⟩ := SingleLength.strip v
    rw [show i+1+(small d+j)=small d+j+1+i by omega]
    exact merge (SingleBlankPeel.up d h x z) b

theorem many (d : Data s) (m i : Nat) (h : i ≤ m) :
    ∃ A, Can s A ∧ More A (m*small d+i) := by
  induction m generalizing i with
  | zero =>
    rw [Nat.zero_mul,show i=0 by omega]
    exact ⟨id,⟨_,SingleZeroFlow.nil _⟩,fun v _ => v⟩
  | succ m ih =>
    obtain ⟨j,k,t,u,rfl⟩ := sum m i h
    obtain ⟨A,a,g⟩ := ih j t
    obtain ⟨G,b,f⟩ := pair d u
    refine ⟨_,SingleZeroFlow.combine a b,?_⟩
    intro x y l v p
    rw [Nat.succ_mul,show l+(m*small d+small d+(j+k))=l+(small d+k)+(m*small d+j) by omega]
    exact g (f v p) (by omega)

theorem correct (d : Data s) (n : Nat) : ∃ A, Can s A ∧ Undo A n := by
  cases n with
  | zero => exact ⟨id,⟨_,SingleZeroFlow.nil _⟩,fun v => SingleLength.zero v⟩
  | succ n =>
    obtain ⟨i,m,h,e⟩ := congruence (d.d+1) (n+1+d.d*small d) (Nat.succ_pos _)
    obtain ⟨A,u,g⟩ := many d d.d i (Nat.le_of_lt_succ h)
    refine ⟨_,SingleZeroFlow.combine ⟨_,SingleZeroFlow.padding d m⟩ u,fun v => ?_⟩
    have k := g v (Nat.succ_pos _)
    rw [← Nat.add_assoc,e] at k
    exact SingleTail.finish k

theorem cut (d : Data s) (n : Nat) :
    ∃ k, ∀ {a l t}, Good s a → Writes a (l ++ t) → l.length=n →
      ∃ b r, Good s b ∧ r.length=k ∧ Writes b (t ++ r) := by
  obtain ⟨A,⟨r,q⟩,c⟩ := correct d n
  refine ⟨r.length,?_⟩
  intro a l t o w e
  obtain ⟨b,z,h⟩ := q.2 o
  refine ⟨b,r,z,rfl,fun x => ?_⟩
  have j := w (A x)
  rw [append] at j
  subst n
  exact (h x).trans (SingleList.take (j.trans (lift (c (count _ _)) t)) r)

theorem put (d : Data s) (e : s.w=.D (.L w)) (o : Good s a) :
    Can s (fun x => x ⬝ a) := by
  obtain ⟨A,u,g⟩ := correct d (C s-1)
  apply SingleZeroFlow.replace (SingleZeroFlow.combine u ⟨_,SingleZeroFlow.partialU o⟩)
  intro x
  obtain ⟨y,h,f⟩ := SingleBlankTrigger.tailD d.toScope e a (A x)
  exact f.trans (.ap (g h) (.refl _))

theorem clean (d : Data s) : Can s (eval s · d.v) := by
  obtain ⟨A,u,g⟩ := correct d d.t
  apply SingleZeroFlow.replace (SingleZeroFlow.combine u ⟨_,SingleZeroFlow.stage s⟩)
  intro x
  rw [SingleBlankBase.writes d]
  have h := g (d.adds (A x))
  induction d.v with
  | seed => exact .ap (.refl _) h
  | one _ ih => exact .ap (.refl _) ih
  | both _ ih => exact .ap (.ap (.refl _) ih) (.refl _)

end FrontierResearch.SingleZeroCorrect

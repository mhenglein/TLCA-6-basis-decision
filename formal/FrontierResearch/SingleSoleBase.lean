import FrontierResearch.SingleSoleTriple

/-! The prefix before the final L and LD layers is empty or ends in DDD. Each L layer costs one unit of balance. -/
namespace FrontierResearch.SingleSoleBase
open T SingleWire SingleLength SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleBlankBase (Layers eval)
open SingleOneTail (base)
variable {s : Spec} {w : Word} {a x y z f p : T n}
variable {v : Layers}
open SingleOneTail (Route)
open SingleBlankBase (encode)
open SingleShortBlock (test doubleEnd)
open SingleHot (HasD)
open SingleBalance (Balanced)

def P (s : Spec) := J s+D s

structure Data (s : Spec) where
  m : s.m=0
  r : s.r=0
  hasD : HasD s.w
  short : test 0 0 s.w=false
  d : Nat
  balance : Balanced s.w (d+1)
  ending : (∃ w, s.w=.L w) ∨ (∃ w, s.w=.D (.L w))
  counts : 2 ≤ J s ∧ 1 ≤ D s
  a : Option Word
  v : Layers
  word : s.w=encode a v
  t : Nat
  adds : ∀ {n} (x : T n), Added x t (base s a x)

def groups : Layers → Nat
  | .seed => 0
  | .one v => groups v+1
  | .both v => groups v

theorem count {u : Option Word} (v : Layers) (b : Balanced (encode u v) i) : groups v+1 ≤ i := by
  induction v generalizing i with
  | seed =>
    cases u <;> cases b <;> exact Nat.succ_pos _
  | one v ih =>
    cases b with
    | L h => exact Nat.succ_le_succ (ih h)
  | both v ih =>
    cases b with
    | D h => cases h with
      | L e => exact ih e

theorem budget (c : Data s) : groups c.v ≤ c.d := by
  have h := c.balance
  rw [c.word] at h
  exact Nat.le_of_succ_le_succ (count _ h)

theorem writes (c : Data s) (x : T n) :
    spell (U s) x s.w=eval s (base s c.a x) c.v := by rw [c.word,SingleBlankBase.word]

theorem start {u : Option Word} (e : Route u w) (h : test 0 0 w=false) :
    u=none ∨ ∃ p, u=some (.D p) := by
  induction e with
  | start => exact .inl rfl
  | @resume p => cases p <;> first | contradiction | exact .inr ⟨_,rfl⟩
  | single _ ih => exact ih h
  | both _ ih => rw [test,Bool.or_eq_false_iff] at h;exact ih h.2

def Checks (w : Word) := doubleEnd w=false ∧ test 0 0 w=false ∧
  ∃ d, SingleBalance.score w=some (d+1)

theorem choose (m : s.m=0) (r : s.r=0) (g : HasD s.w) (h : Checks s.w) :
    Nonempty (Data s) := by
  obtain ⟨v,b,d,a⟩ := h
  have j : test 1 0 s.w=false := by
    cases e : test 1 0 s.w with
    | false => rfl
    | true => exact (SingleBlankCriterion.short _ _ e).symm.trans b
  obtain ⟨u,l⟩ := SingleOneTail.route _ _ v j
  obtain ⟨t,f⟩ := SingleBlankBase.layers l
  have e : (∃ w, s.w=.L w) ∨ (∃ w, s.w=.D (.L w)) := by
    rcases SingleOneTail.ends l with k|k|k
    · exact .inr k
    · exact (g 0 k).elim
    exact .inl k
  have q : ∃ i, ∀ {n} (x : T n), Added x i (base s u x) := by
    rcases start l b with rfl|⟨p,rfl⟩
    · exact ⟨0,fun x => .same (.refl _)⟩
    obtain ⟨i,_,k⟩ := SingleSoleTriple.triple m r g p
    exact ⟨i,k⟩
  obtain ⟨i,k⟩ := q
  exact ⟨⟨m,r,g,b,d,SingleBalance.sound a,e,SingleOneTail.count g l,u,t,f,i,k⟩⟩

end FrontierResearch.SingleSoleBase

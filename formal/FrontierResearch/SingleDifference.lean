import FrontierResearch.SingleEnding
import FrontierResearch.SinglePump
import FrontierResearch.SingleUniform

/-! A family with r+1 trailing copies and r+3 left multiplications before D. Closed exchange fails even though all projection depths and open exchange are available. -/
namespace FrontierResearch.SingleDifference
open T SingleWire SingleLength
open SingleSeries (pad iter)

open SingleWord (write)
open SingleHot (power)
open SingleShape (dot)
open SingleSeries (list drop old_pad)
open SingleMany (carry operands more)
open TriadRows (Row kr gr hole)
open LastBlock (basis)

def rule (m r : Nat) := SingleWord.rule (List.replicate m dot)
  (.D (power (r+2))) (List.replicate r dot)

theorem blocked (m r : Nat) : ¬ Complete (basis (rule (m+2) r)) :=
  SingleEnding.last dot dot (List.replicate m dot) _ _

theorem copies (a b x : T n) (s : Row) (m : Nat) :
    let σ := cons x (cons b (cons a Empty.elim))
    sub σ (write s (List.replicate m dot)).term = list (sub σ s.term) a m := by
  dsimp only
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,write,ih,SingleMany.first]
    rfl

theorem lefts (a b x : T n) (r : Nat) :
    sub (cons x (cons b (cons a Empty.elim)))
      (SingleWord.fold Body.fork kr hole (power r)).term = iter a x (r+1) := by
  induction r with
  | zero => rfl
  | succ i ih => rw [power,SingleWord.fold,Body.term,sub,ih]; rfl

def middle (r : Nat) (a x : T n) := iter a x (r+3) ⬝ a

theorem body (m r : Nat) (a b x : T n) :
    sub (cons x (cons b (cons a Empty.elim))) (rule m r).term =
      list (list b a m ⬝ middle r a x) a (r+1) := by
  rw [rule,SingleWord.rule,copies,Body.term,sub,Body.term,sub,copies,SingleWord.fold,
    Body.term,sub,lefts,SingleMany.first]
  rfl

theorem act (m r : Nat) (a b x : T n) :
    Conv (u (rule m r) ⬝ a ⬝ b ⬝ x) (list (list b a m ⬝ middle r a x) a (r+1)) := by
  have h := (Conv.ap (RankPack.two (rule m r).term a b) (.refl x)).trans
    (Conv.beta (rule m r).term x (cons b (cons a Empty.elim)))
  rw [body] at h
  exact h

def call (m r : Nat) (a b : T n) := u (rule m r) ⬝ a ⬝ pad m b

theorem ready {a b : T (n+1)} (ha : Old (rule m r) a) (hb : Old (rule m r) b) :
    Exposes (rule m r) (call m r a b) := expose_u ha (old_pad m hb)

theorem allowed {a b : T (n+1)} (ha : Old (rule m r) a) (hb : Old (rule m r) b) :
    Old (rule m r) (call m r a b) := old_ap (old_ap (old_u _) ha) (old_pad m hb)

theorem run (m r : Nat) (a b x : T n) :
    Conv (call m r a b ⬝ x) (list (b ⬝ middle r a x) a (r+1)) :=
  (act _ _ _ _ _).trans (carry (.ap (drop m b a) (.refl _)) _ _)

theorem give (m r : Nat) (a b x : T n) :
    Added (b ⬝ middle r a x) (r+1) (call m r a b ⬝ x) :=
  before (operands _ _ _) (run _ _ _ _ _)

def route (m r : Nat) (b : T n) : Nat → T n
  | 0 => b
  | i+1 => call m r k (route m r b i)

theorem old {b : T (n+1)} (h : Old (rule m r) b) (i : Nat) :
    Old (rule m r) (route m r b i) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact allowed (old_k _) ih

theorem feed (m r : Nat) (b x : T n) (i : Nat) :
    Added (b ⬝ pad ((r+2)*i) x) ((r+1)*i) (route m r b i ⬝ x) := by
  induction i generalizing x with
  | zero =>
    rw [Nat.mul_zero,Nat.mul_zero]
    exact .same (.refl _)
  | succ i ih =>
    rw [Nat.mul_succ,Nat.mul_succ,pad_add]
    have v : Conv (middle r k x) (pad (r+2) x) := k_two _ _
    exact merge (before (ih _) (.ap (.refl _) v)) (give m r k _ x)

theorem wrap (m r i : Nat) : Wraps (route m r k i : T n) (i+1) := by
  intro x
  have t : Added (pad ((r+2)*i+1) x) ((r+1)*i) (route m r k i ⬝ x) := feed _ _ _ _ _
  rw [show (r+2)*i+1 = (r+1)*i+(i+1) by rw [Nat.succ_mul];omega] at t
  exact remove _ _ t

theorem stock (m r i : Nat) (a y s : T n) :
    ∃ z, Added y ((i+1)*(m+r+1)) z ∧
      Conv (iter (u (rule m r) ⬝ a) y (i+1) ⬝ s) (z ⬝ a) := by
  induction i generalizing s with
  | zero =>
    rw [Nat.one_mul,show m+r+1 = 1+m+r by omega]
    exact ⟨_,more (extend (fun _ => .push (.same (.refl _)) (.refl _)) m a (middle r a s)) a r,
      act m r a y s⟩
  | succ i ih =>
    let p := iter (u (rule m r) ⬝ a) y (i+1)
    have v (b : T n) : Added y ((i+1)*(m+r+1)+1) (p ⬝ b) := by
      obtain ⟨z,h,e⟩ := ih b
      exact .push h e
    rw [Nat.succ_mul (i+1),show (i+1)*(m+r+1)+(m+r+1) = (i+1)*(m+r+1)+1+m+r by omega]
    exact ⟨_,more (extend v m a (middle r a s)) a r,act m r a p s⟩

theorem ident (m r : Nat) : Wraps (route m r (u (rule m r) ⬝ k) (m+r+1) : T n) 0 := by
  intro x
  let i := m+r+1
  let y := pad ((r+2)*i) x
  have v := feed m r (u (rule m r) ⬝ k) x i
  rw [Nat.succ_mul r i] at v
  change Added (u (rule m r) ⬝ k ⬝ y) (r*i+(m+r)+1) _ at v
  obtain ⟨s,t⟩ := strip v
  obtain ⟨z,h,e⟩ := stock m r 0 k y s
  rw [Nat.one_mul] at h
  have j := merge (Added.push h e) t
  rw [show m+r+1+1+(r*i+(m+r)) = (r+2)*i+0 by
    rw [Nat.succ_mul,Nat.succ_mul];unfold i;omega] at j
  exact zero (cancel _ _ j)

theorem all (m r d : Nat) : Represents (basis (rule m r)) (SingleDepth.target d) := by
  match d with
  | 0 =>
    exact SinglePump.represent
      (ready (old_k _) (old (old_ap (old_u _) (old_k _)) (m+r))) (ident m r)
  | 1 => exact SinglePump.represent ⟨k,.atom (.tail _ (.head _)),rfl,_,.refl _⟩ (simple_k 1)
  | j+2 => exact SinglePump.represent (ready (old_k _) (old (old_k _) j)) (wrap m r (j+1))

end FrontierResearch.SingleDifference

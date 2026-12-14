import FrontierResearch.SingleOuterT

/-! A first controlled operand for the outer-t order. The construction
uses the last leading block and the first inner block. -/
namespace FrontierResearch.SingleTFill
open T SingleWire SingleLength SingleGrade SingleTerms
open SingleTail (Form pair shift unpad)
open SingleSeries (pad old_pad)
open SingleShape (Block)
open SingleRetract (eval degrees)
open SingleOuterT (incoming)

def chain (f : Form) := SinglePump.fill (SingleGain.lastKit f)

theorem old_chain {f : Form} {a : T 1} (h : Known f a) (j : Nat) :
    Known f (chain f a j) := SinglePump.old_fill _ h _

theorem pass (f : Form) (a x : T 1) (j : Nat) :
    Added (a ⬝ pad j x) (R f*j) (chain f a j ⬝ x) := by
  have v := SinglePump.feed (SingleGain.lastKit f) a x j
  rw [Nat.one_mul j] at v
  exact v

def C (q : Block) (a : T 1) := pad (degrees q) a
def initial (f : Form) (q : Block) (a : T 1) :=
  U f ⬝ pad (f.ps.length-1) (U f ⬝ pad f.ps.length k) ⬝ pad (f.qs.length+1) (C q a)

def send (f : Form) (p q : Block) (a : T 1) :=
  chain f (initial f q a) (degrees p)

def cost (f : Form) (p : Block) :=
  f.qs.length+f.rest.length+R f+R f*degrees p

variable {f : Form} {p q : Block} {ps qs : List Block}

theorem old_send {a : T 1} (t : Known f a) (p q : Block) : Known f (send f p q a) :=
  old_chain (old_ap (old_ap (old_u _)
    (old_pad _ (old_ap (old_u _) (old_pad _ (old_k _))))) (old_pad _ (old_pad _ t))) _

theorem first (e : f.qs = q :: qs) (a b : T 1) :
    Added (b ⬝ a) f.qs.length (inner f b (C q a)) := by
  unfold inner
  rw [e,args,List.length_cons]
  exact extra (shift (arg b (unpad q a)) (count _ _ _)) _

theorem use_last (s : f.swap = false) (e : f.ps = ps ++ [p]) (a z : T 1) (q : Block) :
    Added (U f ⬝ pad f.ps.length k ⬝ eval z p ⬝ C q a) (R f) (initial f q a ⬝ z) := by
  let b := U f ⬝ pad f.ps.length k
  have h := all f (pad (f.qs.length+1) (C q a)) (pad (f.ps.length-1) b) z
  unfold pair at h
  rw [if_neg (by simp [s])] at h
  have v : Conv (args z (pad (f.ps.length-1) b) f.ps) (b ⬝ eval z p) := by
    rw [e,join,List.length_append,List.length_singleton,Nat.add_sub_cancel]
    exact push (drop z b ps) _
  exact shift (.ap v (skip f _ _)) h

theorem action (s : f.swap = false) (e : f.ps = ps ++ [p]) (d : f.qs = q :: qs) (a x : T 1) :
    Added (x ⬝ a) (cost f p) (send f p q a ⬝ x) := by
  let z := pad (degrees p) x
  have h := merge (first d a (eval z p)) (incoming s _ _)
  have v := shift (push (unpad p x) a) h
  exact merge (merge v (use_last s e a z q)) (pass f _ x _)

end FrontierResearch.SingleTFill

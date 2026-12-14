import FrontierResearch.SingleDouble

/-! U t b x = b P₁ … Pₘ (t Q₁ … Qₙ x) R₁ … Rᵣ.
One available wrapper above r forces every positive odd depth. -/
namespace FrontierResearch.SingleOuterB
open T SingleWire SingleLength SingleGrade SingleTerms
open SingleTail (Form pair shift old_call)
open SingleSeries (pad old_pad)
open SingleShape (Block dot)
open SingleRetract (eval)
open SingleDouble (Tag Mark Read)
open SinglePeriod (sum multiple)

variable {f : Form} {p : Block} {ps : List Block}

/-- The first tail operand activates a partially applied primitive. -/
theorem launch (s : f.swap = true) (a b x : T 1) :
    let z := eval x f.first
    Added (args z (a ⬝ x) f.ps ⬝ inner f b z) (R f+f.rest.length)
      (W f a (U f ⬝ b) ⬝ x) := by
  have h := all f b (a ⬝ x) (eval x f.first)
  unfold pair at h
  rw [if_pos s] at h
  exact merge h (SingleTail.run f a (U f ⬝ b) x)

theorem front (s : f.swap = true) (h : High f) : Per f (f.ps.length+2) := by
  have e : Per f (f.ps.length+1+(R f+f.rest.length)) := by
    apply lower h
    rintro i ⟨a,o,w⟩
    refine ⟨_,old_call o (old_ap (old_u _) (old_k _)),fun x => ?_⟩
    have d := merge (extra (count _ _ _) _) (launch s a k x)
    have v := shift (w x) d
    rw [Nat.add_comm i] at v
    exact remove _ _ v
  exact minus e (sum (base h) (base h)) (by unfold R; omega)

theorem access (e : f.ps = p :: ps) : Read f p (ps.length+R f) := by
  refine ⟨_,SingleTail.pair_old (old_k _) (old_k _),fun z => ?_⟩
  have d := all f k k z
  rw [e,args] at d
  have a := merge (extra (count _ _ _) _) d
  rw [show ps.length+1+R f = 1+(ps.length+R f) by omega] at a
  exact cancel 1 _ a

theorem one (s : f.swap = true) (h : High f) (e : f.ps = dot :: ps) : Per f 1 := by
  obtain ⟨a,o,t⟩ := access e
  have d := expose h o (j := ps.length+R f) t
  have v := front s h
  rw [e,List.length_cons] at v
  exact minus v (minus d (sum (base h) (base h)) (j := ps.length+2)
    (by unfold R; omega)) (by omega)

def cost (f : Form) := R f + (R f*f.ps.length-1)

theorem operand (s : f.swap = true) (m : 0 < f.ps.length) {a : T 1} (ka : Known f a) :
    ∃ b, Known f b ∧ ∀ x, Added (x ⬝ a) (cost f) (b ⬝ x) := by
  let v := pad (f.qs.length+1) a
  have o : Known f (U f ⬝ v) := old_ap (old_u _) (old_pad _ ka)
  obtain ⟨b,t,p⟩ := SingleDeliver.stack f _ f.ps.length o
  refine ⟨_,t,fun x => ?_⟩
  have d := p x
  have gt : 0 < R f*f.ps.length := Nat.mul_pos (Nat.succ_pos f.rest.length) m
  rw [show R f*f.ps.length = R f*f.ps.length-1+1 by omega] at d
  obtain ⟨z,h⟩ := strip d
  have q := shift (arg x (skip f a z)) (lead f v x z)
  unfold pair at q
  rw [if_pos s] at q
  exact merge q h

theorem marker (s : f.swap = true) (m : 0 < f.ps.length) :
    Mark f (cost f+f.ps.length) (f.rest.length+f.rest.length) (f.qs.length+1)
      (1+f.ps.length+1) := by
  intro a ka
  obtain ⟨b,o,p⟩ := operand s m ka
  refine ⟨fun y => W f b (U f ⬝ y),?_,fun y z => ?_⟩
  · unfold W SingleTail.call pair
    simp only [if_pos s]
    exact .more (old_ap (old_u _) (old_pad _ o))
      (SingleDeliver.layers (.more (old_u _) .here) _)
  · let w := eval z f.first
    have v := launch s b y z
    rw [show R f+f.rest.length = f.rest.length+f.rest.length+1 by unfold R; omega] at v
    exact ⟨_,_,merge (p z) (count w _ f.ps),extra (count w y f.qs) w,v⟩

theorem shape (p : Block) : p = dot ∨ p ≠ dot := by
  cases p with
  | leaf w => match w with
    | none => exact .inl rfl
  | fork _ _ => exact .inr (by intro e; cases e)

theorem parity (s : f.swap = true) (h : High f) : Per f 2 := by
  have v := front s h
  cases e : f.ps with
  | nil =>
    rw [e] at v
    exact v
  | cons p ps =>
    rcases shape p with q | q
    · subst p
      exact multiple (one s h e) (Nat.one_dvd _)
    have m : 0 < f.ps.length := by rw [e]; exact Nat.succ_pos _
    have a := SingleDouble.gap h (marker s m) (access e) q
    have b := multiple (base h) (e := f.rest.length*(f.ps.length+3)) ⟨_,rfl⟩
    have c := sum v v
    apply minus (sum b c) a
    unfold cost R
    rw [Nat.succ_mul,Nat.mul_add,Nat.mul_succ]
    omega

end FrontierResearch.SingleOuterB

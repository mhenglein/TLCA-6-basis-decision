import FrontierResearch.HaltLaw

/-! A successful program test gives a strictly decreasing cost along
the actual machine run. Thus success entails a finite halt. -/
namespace FrontierResearch.HaltResult
open T Parallel Head Counts Diagonal Bracket
open Turing HaltRun HaltCost
open HaltLaw (StrictLaws opK opS cap)
open TriadRows (Env e g)

def test (p q h : T 1) (m : CL) := eval p q h (.ap m .k) ⬝ z ⬝ h

theorem run_red {p q h : T 1} (laws : StrictLaws p q h)
    {m v : CL} (r : Red m v) : Steps (eval p q h m) (eval p q h v) := by
  induction r with
  | refl => exact .refl _
  | trans _ _ f g => exact f.trans g
  | ap _ _ f g => exact (f.app g).app (.refl _)
  | k_rule a b => exact laws.1 (eval p q h a) (eval p q h b)
  | s_rule a b c =>
    obtain ⟨_,m,u⟩ := laws.2 (eval p q h a) (eval p q h b) (eval p q h c)
    exact .more m.step u

theorem run_begin {p q h : T 1} (laws : StrictLaws p q h)
    {m v : CL} (r : Begin m v) : Strict (eval p q h m) (eval p q h v) := by
  induction r with
  | s a b c => exact laws.2 (eval p q h a) (eval p q h b) (eval p q h c)
  | left _ a ih => exact left (left ih (eval p q h a)) h
  | thenR _ s ih => exact extend ih (run_red laws s)

theorem advance {p q h : T 1} (laws : StrictLaws p q h) {m v : CL}
    (r : Begin m v) (path : Timed (test p q h m) z i) :
    ∃ j, Timed (test p q h v) z j ∧ j < i :=
  decrease path (left (left (run_begin laws (r.left .k)) z) h)

theorem terminates (M : TM n a) {p s h : T 1} (laws : StrictLaws p s h)
    {q l r i} (path : Timed (test p s h (config M q l r)) z i) :
    ∃ b, Halts M q l r b := by
  induction i using Nat.strongRecOn generalizing q l r with
  | ind i ih =>
    have step := transition M q l r
    cases eq : M.step q (top M.blank r) with
    | halt b => exact ⟨b,.stop eq⟩
    | right q' w =>
      rw [eq] at step
      obtain ⟨j,next,lt⟩ := advance laws step path
      obtain ⟨b,done⟩ := ih j lt next
      exact ⟨b,.right eq done⟩
    | left q' w =>
      rw [eq] at step
      obtain ⟨j,next,lt⟩ := advance laws step path
      obtain ⟨b,done⟩ := ih j lt next
      exact ⟨b,.left eq done⟩

theorem eval_mark {p q h h' : T 1} (eq : Conv h h') (m : CL) :
    Conv (eval p q h m) (eval p q h' m) := by
  induction m with
  | k | s => exact .refl _
  | ap _ _ f g => exact .ap (.ap f g) eq

theorem observation {m : CL} (ok : Complete (Packed.input m)) :
    ∃ σ : Env, StrictLaws (opK σ 1) (opS σ 1) (cap 1) ∧
      Conv (test (opK σ 1) (opS σ 1) (cap 1) m) z := by
  let a := PackedDecision.tasks Packed.scheme m
  obtain ⟨σ,pass,eq⟩ := PackedForce.recover_eq Packed.six (Packed.selects a) ok
  have ek := HaltFresh.eraser (PackedProbe.erase pass)
  refine ⟨σ,HaltLaw.strict (HaltLaw.laws ek eq),?_⟩
  let τ : Env := PackedSwitch.args K.term (σ g)
  have value : Conv (TriadRows.run τ a) z := by
    have changeRow : Conv (TriadRows.run σ a) (TriadRows.run τ a) := by
      refine Force.body_ext a ?_
      intro i
      match i with
      | none | some none => exact .refl _
      | some (some none) =>
        have h := Cancel.conv_substitute ek (fun i : V 0 => var (n := 1) (some i))
        erw [sub_renaming _ (n := 1) some,sub_renaming _ (n := 1) some] at h
        exact h
    exact changeRow.symm.trans (pass _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  unfold a at value
  rw [PackedDecision.calculation] at value
  let r := PackedMachine.mark (k : T 1)
  have old : Conv (test (opK σ 1) (opS σ 1) r m) z := by
    unfold test opK opS HaltFresh.G
    rw [← PackedDecision.wk_lit]
    exact value
  have c := HaltLaw.cap_mark (n := 1)
  exact (Conv.ap (.ap (eval_mark c.symm (.ap m .k)) (.refl z)) c.symm).trans old

def program (M : TM n a) (xs : List Bool) :=
  config M M.start [] (xs.map M.digit)

def reduction (M : TM n a) (xs : List Bool) := Packed.input (program M xs)

theorem halts (M : TM n a) (xs : List Bool) (h : Complete (reduction M xs)) :
    ∃ b, Runs M xs b := by
  obtain ⟨σ,laws,ok⟩ := observation (m := program M xs) h
  obtain ⟨_,path⟩ := Timed.measure (expose_name ok)
  exact terminates M laws path

/-- A zero halt is precisely a positive instance. Divergence and a one
halt are both negative, for different reasons. -/
theorem accepts_zero (M : TM n a) (xs : List Bool) :
    Complete (reduction M xs) ↔ Runs M xs false := by
  constructor
  · intro h
    obtain ⟨b,run⟩ := halts M xs h
    cases b with
    | false => exact run
    | true => exact (Packed.one (m := program M xs) (simulate run) h).elim
  · intro run
    exact Packed.zero (m := program M xs) (simulate run)

end FrontierResearch.HaltResult

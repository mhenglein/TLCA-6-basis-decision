import FrontierResearch.SinglePrefix
import FrontierResearch.SinglePath

/-! Exclude an iterated older head followed by a bare operand, in either
order. Unlike the composition obstruction the test here is x (f x). -/
namespace FrontierResearch.SinglePower
open SingleTrace SingleHead SingleShape
open TriadRows (Row kr gr hole)
open LastBlock (basis)

def times (op : α → α → α) (t z : α) : Nat → α
  | 0 => z
  | n+1 => op t (times op t z n)

def rule (i : Bool) (j : Nat) : Row :=
  .fork (times Body.fork (letter i) hole (j+1)) (letter (!i))

def valid (c : Row) (p : Raw) := old p ∨ ¬ Hit c p

def fine (c : Row) : Raw → Prop
  | p ⋄ q => fine c p ∧ fine c q ∧ valid c q
  | _ => True

theorem initial (h : old p) : fine c p := by
  induction p with
  | name | k | u => trivial
  | ap _ _ f g => exact ⟨f h.1,g h.2,.inl h.2⟩

theorem no_stop (h : Hit c (t ⋄ z)) (w : Hit c v) : Hit c (t ⋄ v) :=
  transport (hit_closed c) h (.ap .same (.win w))

theorem repeat_head (j : Nat)
    (h : Hit c (times Raw.ap t z (j+1))) : Hit c (times Raw.ap t z (j+2)) :=
  no_stop h h

theorem internal (j : Nat) (a : fine c t) (b : fine c z) (v : valid c z)
    (n : ¬ Hit c (times Raw.ap t z (j+1))) : fine c (times Raw.ap t z (j+1)) := by
  induction j with
  | zero => exact ⟨a,b,v⟩
  | succ j ih =>
    have e := fun h => n (repeat_head j h)
    exact ⟨a,ih e,.inr e⟩

theorem run_times (t : Row) (j : Nat) :
    run a b z (times Body.fork t hole j) = times Raw.ap (run a b z t) z j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [times,run,ih]; rfl

theorem maintain (i : Bool) (j : Nat) (m : Step (rule i j) p q)
    (h : fine (rule i j) p) (n : ¬ Hit (rule i j) q) : fine (rule i j) q := by
  induction m with
  | k => exact h.1.2.1
  | left m ih => exact ⟨ih h.1 (fun e => n (hit_ap e _)),h.2⟩
  | @u a b z =>
    have ha := h.1.1.2
    have hb := h.1.2
    have hz := h.2
    have ht : fine (rule i j) (run a b z (letter i)) := by
      cases i
      · exact ha.1
      · exact hb.1
    have hd : fine (rule i j) (run a b z (letter (!i))) ∧
        valid (rule i j) (run a b z (letter (!i))) := by
      cases i
      · exact hb
      · exact ha
    let t := run a b z (letter i)
    have bad : ¬ Hit (rule i j) (times Raw.ap t z (j+1)) := by
      intro e
      apply n
      change Hit (rule i j) (run a b z (times Body.fork (letter i) hole (j+1)) ⋄ _)
      rw [run_times]
      exact hit_ap e _
    change fine (rule i j) (run a b z (times Body.fork (letter i) hole (j+1)) ⋄ _)
    rw [run_times]
    exact ⟨internal j ht hz.1 hz.2 bad,hd⟩

theorem follow (i : Bool) (j : Nat) (s : Path (rule i j) p q) (h : fine (rule i j) p)
    (n : ¬ Hit (rule i j) q) : fine (rule i j) q := by
  induction s with
  | done => exact h
  | more m t ih =>
    apply ih _ n
    apply maintain i j m h
    exact fun e => n (preserve (fun r => (hit_step r).mp) t e)

theorem required (h : Complete (basis c)) :
    ∃ p q r, old p ∧ Path c (p ⋄ X) (X ⋄ q) ∧ Path c q (F ⋄ r) ∧ Path c r X := by
  obtain ⟨p,a,b⟩ := probe h (.ap (.var none) (.ap (.var (some none)) (.var none)))
  obtain ⟨q,r,d⟩ := unary b
  obtain ⟨v,s,e⟩ := unary d
  exact ⟨p,q,v,a,r,s,bare e⟩

theorem blocked (i : Bool) (j : Nat) : ¬ Complete (basis (rule i j)) := by
  intro complete
  obtain ⟨p,q,r,o,s,t,u⟩ := required complete
  have h : fine (rule i j) (p ⋄ X) :=
    ⟨initial o,True.intro,.inr (no_hit (p := X) rfl)⟩
  have a := follow i j s h (no_hit (p := X ⋄ q) rfl)
  rcases a.2.2 with v | v
  · exact preserve step_old u (preserve step_old t v).2 rfl
  · exact v ⟨_,t,rfl⟩

/-- The four C038 survivors for two uses of the earlier T, both orders. -/
theorem smallest (i : Bool) :
    let t := letter i
    let b := letter (!i)
    ¬ Complete (basis (.fork t (.fork (.fork b hole) t))) ∧
    ¬ Complete (basis (.fork (.fork b (.fork t hole)) t)) ∧
    ¬ Complete (basis (.fork (.fork t (.fork t hole)) b)) ∧
    ¬ Complete (basis (.fork t (.fork (.fork t hole) b))) := by
  refine ⟨SingleStack.last_fails ?_,?_,blocked i 1,SingleStack.last_fails ?_⟩
  · cases i <;> rfl
  · cases i with
    | false => exact SinglePath.odd rfl
    | true => exact SinglePrefix.blocked (.ap (.ap .first (.ap .b .x)) .b) []
  · cases i <;> rfl

end FrontierResearch.SinglePower

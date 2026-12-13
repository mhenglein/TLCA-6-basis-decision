import FrontierResearch.Timed

/-! Projecting a deterministic head path along a parallel contraction
can skip a step but cannot add one. -/
namespace FrontierResearch.HaltCost
open T Parallel Head

theorem project {a b c : T n} (m : Move a b) (r : Step a c) :
    Step b c ∨ ∃ d, Move c d ∧ Step b d := by
  induction m generalizing c with
  | beta u v =>
    cases r with
    | beta f g => exact .inl (f.plug g)
    | ap f g =>
      cases f with
      | lam f => exact .inr ⟨_,.beta _ _,f.plug g⟩
  | left m ih =>
    cases r with
    | beta => cases m
    | ap f g =>
      rcases ih f with e | ⟨_,move,step⟩
      · exact .inl (.ap e g)
      · exact .inr ⟨_,.left move,.ap step g⟩

theorem parallel {a b : T n} {i : V n} (run : Timed a (var i) l) (r : Step a b) :
    ∃ k, Timed b (var i) k ∧ k ≤ l := by
  induction l generalizing a b with
  | zero =>
    cases run
    cases r
    exact ⟨0,.done _,Nat.le_refl _⟩
  | succ l ih =>
    cases run with
    | next m p =>
      rcases project m r with q | ⟨d,m',q⟩
      · obtain ⟨k,h,e⟩ := ih p q
        exact ⟨k,h,Nat.le_succ_of_le e⟩
      · obtain ⟨k,h,e⟩ := ih p q
        exact ⟨k+1,.next m' h,Nat.succ_le_succ e⟩

theorem nonincrease {a b : T n} {i : V n} (run : Timed a (var i) l) (r : Steps a b) :
    ∃ k, Timed b (var i) k ∧ k ≤ l := by
  induction r generalizing l with
  | refl => exact ⟨l,run,Nat.le_refl _⟩
  | more h _ ih =>
    obtain ⟨_,p,e⟩ := parallel run h
    obtain ⟨k,q,f⟩ := ih p
    exact ⟨k,q,Nat.le_trans f e⟩

def Strict (a b : T n) := ∃ u, Move a u ∧ Steps u b

theorem extend {a b c : T n} (p : Strict a b) (q : Steps b c) : Strict a c := by
  obtain ⟨u,m,h⟩ := p
  exact ⟨u,m,h.trans q⟩

theorem left {a b : T n} (p : Strict a b) (x : T n) : Strict (a ⬝ x) (b ⬝ x) := by
  obtain ⟨u,m,h⟩ := p
  exact ⟨_,.left m,h.app (.refl _)⟩

theorem decrease {a b : T n} {i : V n} (run : Timed a (var i) l) (p : Strict a b) :
    ∃ k, Timed b (var i) k ∧ k < l := by
  obtain ⟨u,m,h⟩ := p
  cases run with
  | done => cases m
  | next m' q =>
    cases m.unique m'
    obtain ⟨k,r,e⟩ := nonincrease q h
    exact ⟨k,r,Nat.lt_succ_of_le e⟩

end FrontierResearch.HaltCost

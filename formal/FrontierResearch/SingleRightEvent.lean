import FrontierResearch.SingleRightTrack

/-! Extract a strictly shorter positive passage through the rightmost occurrence. -/
namespace FrontierResearch.SingleRightEvent
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (basis)
open SingleRightForm
variable {a b t z p q x y : Raw} {e r s l : List Raw} {i j k n m N : Nat}

open SingleRightTrack

def IH (N : Nat) := ∀ {p t e r n m}, n<N → Pass rule p t e r n →
  On rule t r m → Earn N ∨ Bound p t e r n

theorem two (u : Pass rule t (Q t) e s i) (v : Pass rule t t s r j)
    (act : On rule t r m) (k : i+j<N)
    (h : Bound t (Q t) e s i) (f : Bound t t s r j) :
    Earn N ∨ e.length ≤ r.length := by
  by_cases eq : e.length ≤ r.length
  · exact .inr eq
  have l := h.1
  have g := f.1
  have z : ahead t t := (h.2 (by omega)).1
  have live' : Live rule (R t) := ⟨_,_,.right u (.right v act)⟩
  obtain ⟨_,w,y⟩ := (f.2 (by omega)).2 z live'
  exact .inl ⟨_,_,_,_,_,_,_,_,k,u,v,act,by omega,by omega,by omega,l,y,z,w⟩

theorem inside (h : IH N) (w : Walk rule a b t tri thd e r n)
    (act : On rule t r m) (k : n<N) : Earn N ∨ e.length ≤ r.length := by
  cases w with
  | left v =>
    cases v
    exact .inr (Nat.le_succ _)
  | right p g =>
    rcases h (by omega) p (along g act) with s|u
    · exact .inl s
    cases g with
    | left v =>
      cases v
      exact .inr u.1
    | right y z =>
      cases z
      rcases h (by omega) y act with l|f
      · exact .inl l
      exact two p y act k u f

theorem next (h : IH N) (v : Pass rule p t e r N) (act : On rule t r m) :
    Earn N ∨ Bound p t e r N := by
  cases casesPass v with
  | step s g => exact (h (by omega) g act).imp_right (raise s)
  | k => exact .inr baseK
  | u g => exact (h (by omega) g (.left act)).imp_right (bareU g)
  | one =>
    apply Or.inr
    simp only [Bound,List.length_cons]
    exact ⟨by omega,fun _ => by exfalso;omega⟩
  | inner f u =>
    rcases h (by omega) f (.right u act) with g|b
    · exact .inl g
    exact (h (by omega) u act).imp_right (chain f b)
  | endBlock f u =>
    rcases h (by omega) f (along u act) with g|b
    · exact .inl g
    exact (inside h u act (by omega)).imp_right (block b)

theorem trace (v : Pass rule p t e r n) (act : On rule t r m) :
    Earn n ∨ Bound p t e r n := by
  induction n using Nat.strongRecOn generalizing p t e r m with
  | ind n ih =>
    apply next _ v act
    intro _ _ _ _ i _ k u w
    exact (ih i k u w).imp_left (fun q => grow q (Nat.le_of_lt k))

theorem projection (v : Pass rule p X [F,F] [] n) : Earn n := by
  rcases trace v (.hit rfl) with g|b
  · exact g
  exact (Nat.not_succ_le_self _ b.1).elim

theorem necessary (h : Complete (basis rule)) : ∃ n, Earn n := by
  obtain ⟨_,_,_,v⟩ := obstruction h
  exact ⟨_,projection v⟩

end FrontierResearch.SingleRightEvent

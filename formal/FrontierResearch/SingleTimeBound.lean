import FrontierResearch.SingleTimeBase

/-! A maximal pass through a live operator must be strictly later than self-application. -/
namespace FrontierResearch.SingleTimeBound
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleTimeBase

open SingleShadowBase (Limit Top Tower same equal reserved reserve forbid)

def Delay (c : Row) (p t : Raw) := (¬Live c p) ∨ Later c (p ⋄ t) (t ⋄ t)

def Bound (c : Row) (p t : Raw) (e r : List Raw) :=
  Limit c (p ⋄ t) t e r 1 ∧ (e.length=r.length+1 → Delay c p t)

def IH (c : Row) (N : Nat) := ∀ {p t : Raw} {e r : List Raw} {n m : Nat},
  Pass c p t e r n → On c t r m → n<N → Bound c p t e r

theorem weak (h : Delay c p t) : After c (p ⋄ t) t := by
  rcases h with d|l
  · exact both (any d) refl
  exact SingleTimeBase.trans (weaken l) (both refl refl)

theorem strict (h : IH c N) (p : Pass c t t e r n)
    (a : On c t r m) (l : n<N) : e.length ≤ r.length := by
  obtain ⟨⟨s,_⟩,e'⟩ := h p a l
  by_cases j : e.length=r.length+1
  · rcases e' j with u|u
    · exact (u ⟨_,_,a⟩).elim
    exact (no_loop u ⟨_,_,.right p a⟩).elim
  omega

def skip (x y : Row) (f : List Row) := same x y || f.any (same (.fork x y))

theorem right (h : IH c N) (res : reserved c a b z f)
    (p : Pass c (run a b z x) (run a b z y) e r n)
    (w : On c (run a b z y) r m) (k : n<N) (q : skip x y f) : e.length ≤ r.length := by
  rw [skip,Bool.or_eq_true] at q
  rcases q with u|u
  · cases equal u
    exact strict h p w k
  obtain ⟨⟨le,t⟩,_⟩ := h p w k
  have ne : e.length ≠ r.length+1 := fun l => forbid res u (SingleShadowBase.top (t l))
  omega

def pairs : Row → Bool
  | .leaf _ => false
  | .fork x y => (same x hole && same y hole) || (pairs x && pairs y)

theorem compare (h : pairs d) : After c (run a b z d) (z ⋄ z) := by
  induction d with
  | leaf => contradiction
  | fork x y ih jh =>
    rw [pairs,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [equal hx,equal hy];exact refl
    exact both (ih hx) (jh hy)

def Price (c : Row) (p t : Raw) (e r : List Raw) (i : Nat) :=
  Limit c p t e r (i+1) ∧ (e.length = r.length + (i+1) → After c p (t ⋄ t))

theorem left (u : Price c p t (z::e) r (i+1)) : Price c (p ⋄ z) t e r i := by
  refine ⟨SingleShadowBase.down u.1,fun eq => ?_⟩
  have k : (z::e).length = r.length+(i+1+1) := by rw [List.length_cons];omega
  intro e n v
  exact SingleTimeBase.trans (erase (t:=z) (SingleShadowBase.top (u.1.2 k))) (u.2 k) v

theorem lift (u : Bound c p z e s) (v : Price c z t s r i) :
    Price c (p ⋄ z) t e r (i+1) := by
  have a := u.1.1
  have b := v.1.1
  exact ⟨SingleShadowBase.up u.1 v.1,fun _ =>
    SingleTimeBase.trans (weak (u.2 (by omega))) (v.2 (by omega))⟩

theorem bottom (u : Bound c p z e s) (v : After c z (t ⋄ t))
    (g : s.length≤r.length) (h : s.length=r.length → ¬headK c t) :
    Price c (p ⋄ z) t e r 0 := by
  have := u.1.1
  exact ⟨SingleShadowBase.zero u.1 g h,fun _ =>
    SingleTimeBase.trans (weak (u.2 (by omega))) v⟩

end FrontierResearch.SingleTimeBound

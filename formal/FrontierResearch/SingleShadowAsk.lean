import FrontierResearch.SingleShadowBase

/-! A structural test with a loose bound or a K at every level of equality. -/
namespace FrontierResearch.SingleShadowAsk
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead
open TriadRows (kr gr hole)
variable {c d x y q : Row} {a b p other t z : Raw} {e r s l : List Raw} {i j k n m h N : Nat}
variable {f g : List Row} {v : V 3}
open SingleShadowBase

open SingleYield (ap)

/-- The Boolean on a loose query rules out a K-headed input at equality.
A tight query with index j asks for a tower of height j+1 at equality. -/
inductive Query
  | loose : Bool → Int → Query
  | tight : Nat → Query

def answer (c : Row) (p t : Raw) (e r : List Raw) : Query → Prop
  | .loose b d => (e.length : Int) ≤ r.length+d ∧
        ((e.length : Int) = r.length+d → b → ¬headK c t)
  | .tight i => Limit c p t e r (i+1)

def leaf : Query → Bool
  | .loose req d => decide (0<d) || (decide (d=0) && !req)
  | .tight _ => true

def onLeft (mark : Bool) (L : Query → Bool) : Query → Bool
  | .tight i => L (.tight (i+1))
  | .loose req d => L (.loose req (d+1)) ||
      (mark && decide (0≤d) && !req && L (.tight (d.toNat+1))) ||
      (mark && decide (d=0) && req && L (.tight 0))

def onRight (mark seen last : Bool) (R : Query → Bool) : Query → Bool
  | .loose req d => R (.loose (req && !seen) (if mark then d else d-1))
  | .tight i => if mark then R (.loose false i) else
    match i with
    | 0 => last || R (.loose (!seen) 0)
    | j+1 => R (.tight j)

/-- Record the left siblings already traversed by a right step. -/
def ask (v : V 3) : Row → List Row → Query → Bool
  | .leaf i, _, r => !(decide (i=v)) || leaf r
  | .fork a b, f, r =>
    let mark := f.any (same (.fork a b))
    let seen := (a::f).any (same (.leaf v))
    onLeft mark (ask v a f) r &&
      onRight mark seen (same b (.leaf v)) (ask v b (a::f)) r

variable {mode : Query} {L R : Query → Bool} {mark seen lit : Bool}

theorem tip (h : leaf mode) : answer c t t e e mode := by
  cases mode with
  | loose req d =>
    simp only [leaf,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at h
    exact ⟨by omega,by intro _ h'; simp [h'] at h; omega⟩
  | tight => exact ⟨by omega,by intro _; exfalso; omega⟩

theorem extra (v : ¬headK c (p ⋄ z)) (g : Limit c p t (z::e) r (j+2)) :
    e.length ≤ r.length+j := by
  obtain ⟨h,u⟩ := down g
  have w : e.length ≠ r.length+(j+1) := fun l => v (top (u l))
  omega

theorem noTie (v : ¬headK c (p ⋄ z)) (g : Limit c p t (z::e) r 1) :
    answer c (p ⋄ z) t e r (.loose true 0) := by
  obtain ⟨h,u⟩ := g
  rw [List.length_cons] at h u
  refine ⟨by omega,fun _ _ m => ?_⟩
  have w : Top c p t := u (by omega)
  exact v (early (SingleArity.trans (ap (w.2 m) z) (.more .k .done)) m)

theorem goLeft (v : mark → ¬headK c (p ⋄ z))
    (ih : ∀ m, L m → answer c p t (z::e) r m)
    (g : onLeft mark L mode) : answer c (p ⋄ z) t e r mode := by
  cases mode with
  | tight i => exact down (ih (.tight _) g)
  | loose req d =>
    simp only [onLeft,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
      decide_eq_true_eq] at g
    rcases g with (a|⟨⟨⟨h,s⟩,h'⟩,m⟩)|⟨⟨⟨h,rfl⟩,rfl⟩,m⟩
    · obtain ⟨u,w⟩ := ih _ a
      rw [List.length_cons] at u w
      exact ⟨by omega,fun _ => w (by omega)⟩
    · have := extra (j:=d.toNat) (v h) (ih _ m)
      exact ⟨by omega,fun _ n => by rw [h'] at n; contradiction⟩
    exact noTie (v h) (ih _ m)

end FrontierResearch.SingleShadowAsk

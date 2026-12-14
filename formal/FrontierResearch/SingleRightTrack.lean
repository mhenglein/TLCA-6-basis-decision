import FrontierResearch.SingleRightForm

/-! Record the passes along the left spine when activation is early enough. -/
namespace FrontierResearch.SingleRightTrack
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleFollow SingleFollowHead SingleTimeBase
open TriadRows (kr gr hole)
open LastBlock (basis)
open SingleRightForm
variable {a b t z p q x y : Raw} {e r s l : List Raw} {i j k n m N : Nat}

def ahead (p t : Raw) := After rule (R t) (p ⋄ t)

/-- Keep the actual prefix, operand lists and the two pass costs.
The last parameter counts failures of an individual gain to equal one. -/
inductive Spine (t : Raw) : Raw → List Raw → List Raw → Nat → Nat → Prop
  | step {p q : Raw} {e r : List Raw} {n j : Nat} :
      Step rule p q → Later rule (R t) (q ⋄ t) → Spine t q e r n j →
      Spine t p e r (n+1) j
  | k {y : Raw} {e : List Raw} : Spine t .k (y::e) e 1 0
  | u {y z : Raw} {e r : List Raw} {n j : Nat} :
      Pass rule y (t ⋄ z) (R z::e) r n → r.length=e.length+j →
      Spine t .u (y::z::e) (z::r) (n+1) j
  | inner {a b : Raw} {e s r : List Raw} {n m i j : Nat} :
      Pass rule b (a ⋄ t) (R t::e) s n → s.length=e.length+i →
      After rule (b ⋄ (a ⋄ t)) (a ⋄ t) → Later rule (R t) (a ⋄ t) →
      Spine t a s r m j → Spine t (.u ⋄ a ⋄ b) e r (n+m+1) (i+j)

theorem below (v : ahead (.u ⋄ a ⋄ b) t) (b' : After rule (b ⋄ (a ⋄ t)) (a ⋄ t)) :
    Later rule (R t) (a ⋄ t) := by
  intro e n u
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    obtain ⟨_,_,l,w⟩ := v u
    obtain ⟨_,rfl,h⟩ := take fire w
    rcases parts h with x|⟨_,_,_,rfl,_,r⟩
    · obtain ⟨_,_,m,f⟩ := b' x
      exact ⟨_,_,by omega,f⟩
    obtain ⟨_,_,m,f⟩ := ih _ (by omega) r
    exact ⟨_,_,by omega,f⟩

def Bound (p t : Raw) (e r : List Raw) (n : Nat) :=
  e.length ≤ r.length+1 ∧ (r.length ≤ e.length →
    After rule (p ⋄ t) t ∧ (ahead p t → Live rule (R t) →
      ∃ k, Spine t p e r n k ∧ k + e.length = r.length+1))

def Earn (N : Nat) := ∃ (t : Raw) (e s r : List Raw) (i j m k : Nat),
  i+j < N ∧ Pass rule t (Q t) e s i ∧ Pass rule t t s r j ∧ On rule t r m ∧
  r.length < e.length ∧ s.length ≤ e.length ∧ r.length ≤ s.length ∧
  e.length ≤ s.length+1 ∧ k+s.length=r.length+1 ∧
  ahead t t ∧ Spine t t s r j k

theorem grow (g : Earn n) (v : n≤N) : Earn N := by
  obtain ⟨_,_,_,_,_,_,_,_,l,s⟩ := g
  exact ⟨_,_,_,_,_,_,_,_,Nat.lt_of_lt_of_le l v,s⟩

theorem raise (s : Step rule p q) (h : Bound q t e r n) : Bound p t e r (n+1) := by
  refine ⟨h.1,fun k => ?_⟩
  obtain ⟨a,b⟩ := h.2 k
  refine ⟨weaken (before (.left s) a),fun r l => ?_⟩
  have y : Later rule (R t) (q ⋄ t) := by
    intro e j v
    obtain ⟨_,_,le,x⟩ := r v
    obtain ⟨_,rfl,h⟩ := take (.left s) x
    exact ⟨_,_,by omega,h⟩
  obtain ⟨_,v,u⟩ := b (weaken y) l
  exact ⟨_,.step s y v,u⟩

theorem bareU (s : Pass rule y (t ⋄ z) (R z::e) r n)
    (b : Bound y (t ⋄ z) (R z::e) r n) :
    Bound .u t (y::z::e) (z::r) (n+1) := by
  have g := b.1
  simp only [List.length_cons] at g
  refine ⟨by simp only [List.length_cons];omega,
    fun _ => ⟨both (any noU) refl,fun _ _ => ?_⟩⟩
  refine ⟨r.length-e.length,.u s (by omega),?_⟩
  simp only [List.length_cons]
  omega

theorem baseK : Bound .k t (y::e) e 1 :=
  ⟨Nat.le_refl _,fun _ => ⟨both (any noK) refl,fun _ _ => ⟨0,.k,Nat.zero_add _⟩⟩⟩

theorem chain (v : Pass rule b (a ⋄ t) (R t::e) s i)
    (h : Bound b (a ⋄ t) (R t::e) s i) (u : Bound a t s r j) :
    Bound (.u ⋄ a ⋄ b) t e r (i+j+1) := by
  have l := h.1
  rw [List.length_cons] at l
  have k := u.1
  refine ⟨by omega,fun e' => ?_⟩
  have b' : After rule (b ⋄ (a ⋄ t)) (a ⋄ t) := (h.2 (by rw [List.length_cons];omega)).1
  obtain ⟨x,y⟩ := u.2 (by omega)
  have v' : After rule (R t) t := both refl (both refl refl)
  refine ⟨weaken (before fire (both (SingleTimeBase.trans b' x) v')),fun c l => ?_⟩
  have z : Later rule (R t) (a ⋄ t) := below c b'
  obtain ⟨m,v₀,l₀⟩ := y (weaken z) l
  exact ⟨_,.inner (i:=s.length-e.length) v (by omega) b' z v₀,by omega⟩

theorem block (h : Bound (b ⋄ (a ⋄ t)) (R t) e s i)
    (l : s.length≤r.length) :
    Bound (.u ⋄ a ⋄ b) t e r (i+j+1) := by
  have g := h.1
  refine ⟨by omega,fun e' => ?_⟩
  have u : Later rule (.u ⋄ a ⋄ b ⋄ t) (R t) := before fire (h.2 (by omega)).1
  refine ⟨SingleTimeBase.trans (weaken u) (both refl (both refl refl)),fun c live' => ?_⟩
  apply False.elim
  apply no_loop _ live'
  intro e n x
  obtain ⟨_,_,i,t⟩ := c x
  obtain ⟨_,_,j,y⟩ := u t
  exact ⟨_,_,Nat.lt_of_lt_of_le j i,y⟩

end FrontierResearch.SingleRightTrack

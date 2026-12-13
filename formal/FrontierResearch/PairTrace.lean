import FrontierResearch.TriadHead

/-! A choice on two holes. All earlier names may be used freely.
We analyze the choice before substituting either of its branches. -/
namespace FrontierResearch.PairTrace
open T Parallel Head Cancel
open Counts (path_left)

abbrev X (n : Nat) : V (n+1) := none
abbrev L (n : Nat) : V (n+2) := some none
abbrev R (n : Nat) : V (n+2) := none

def env (p q : T (n+1)) : V (n+2) → T (n+1) :=
  cons q (cons p (fun i => var (some i)))

def put (j q : T (n+1)) := sub (cons q (fun i => var (some i))) j

def chain (c : T (n+2)) (p : T (n+1)) : Nat → T (n+1)
  | 0 => var none
  | m+1 => sub (env p (chain c p m)) c

def gate (c : T (n+2)) (p j : T (n+1)) :=
  sub (env p (put j (chain c p 7))) c

/-- Expose all occurrences of the final name as substitutions for the two
branches. Extra arguments may contain copies of *either* branch. -/
def inside (c : T (n+2)) (j : T (n+1)) : T (n+2) :=
  sub (cons (ren (up some) j) (fun i => var (some i))) c

theorem expand (c : T (n+2)) (p j d : T (n+1)) :
    sub (env p (put j d)) c = sub (env p d) (inside c j) := by
  unfold inside
  rw [sub_sub]
  congr 1
  funext i
  cases i with
  | none =>
    change put j d = sub (env p d) (ren (up some) j)
    rw [sub_ren]
    unfold put
    congr 1
    funext i
    cases i <;> rfl
  | some i => cases i <;> rfl

def Reaches (s : T n) (i : V n) (k : Nat) :=
  ∃ t, Path s t ∧ Spine i t k

theorem carry {s : T m} {i k} (hd : Spine i s k) {σ : V m → T n} {j l}
    (p : Reaches (σ i) j l) : Reaches (sub σ s) j (l+k) := by
  induction hd with
  | base => exact p
  | @push _ a _ h ih =>
    obtain ⟨t,q,b⟩ := ih
    exact ⟨_,path_left q (sub σ a),.push b⟩

theorem repeat_count {k : Nat} {c : T (n+2)} (p : T (n+1))
    (r : Reaches c (R n) k) (m : Nat) :
    Reaches (chain c p m) (X n) (k*m) := by
  induction m with
  | zero => exact ⟨_,.refl _,.base⟩
  | succ m ih =>
    rw [Nat.mul_succ]
    obtain ⟨t,q,h⟩ := r
    let σ := env p (chain c p m)
    obtain ⟨u,b,a⟩ := carry h (σ := σ) ih
    exact ⟨_,(q.substitute σ).trans b,a⟩

theorem right_path {c : T (n+2)} (p : T (n+1))
    (r : Path c (var (R n))) (m : Nat) :
    Path (chain c p m) (var (X n)) := by
  induction m with
  | zero => exact .refl _
  | succ m ih => exact (r.substitute (env p (chain c p m))).trans ih

/-- A selected right branch with positive count may still use the left
branch inside one of its extra arguments. That gives exactly p. -/
theorem six_only {p d : T (n+1)} (hp : Spine (X n) p 6)
    (hd : Reaches d (X n) b) (big : 6 < b)
    {u : T (n+2)} {t} (q : Path (sub (env p d) u) t) (h : Spine (X n) t 6) :
    Conv (sub (env p d) u) p := by
  obtain ⟨v,i,k,a,s,rest⟩ := trace q h
  cases i with
  | none =>
    obtain ⟨w,e,f⟩ := carry s (σ := env p d) hd
    obtain ⟨_,wpath,r⟩ := expose ((steps_conv e.steps).symm.trans (steps_conv rest.steps)) h
    have eq := (same_spine f wpath r).2
    exact (Nat.not_le_of_lt big (eq ▸ Nat.le_add_right b k)).elim
  | some i =>
    cases i with
    | none =>
      have c := (same_spine (s.substitute (σ := env p d) hp) rest h).2
      have zero : k = 0 := Nat.add_left_cancel (show 6 + k = 6 + 0 from c)
      subst k
      cases s
      exact steps_conv (a.substitute (env p d)).steps
    | some j =>
      have old : Spine (n := n+1) (some j) (env p d (some (some j))) 0 := .base
      cases (same_spine (s.substitute (σ := env p d) old) rest h).1

theorem remaining {k : Nat} {s u t : T n} (p : Timed s t l) (h : Spine i t k)
    (q : Path s u) : ∃ r, Timed u t r ∧ r ≤ l := by
  induction q generalizing l with
  | refl => exact ⟨_,p,Nat.le_refl _⟩
  | more move _ ih =>
    cases p with
    | done => exact (h.stuck move).elim
    | next move' tail =>
      cases move.unique move'
      obtain ⟨d,w,b⟩ := ih tail
      exact ⟨_,w,Nat.le.step b⟩

theorem back_right {d j : T (n+1)} (z : Path d (var (X n))) {t}
    (q : Timed (put j d) t l) (h : Spine (X n) t 6) :
    ∃ v r, Timed j v r ∧ Spine (X n) v 6 ∧ r ≤ l := by
  let σ := cons d (fun i : V n => var (n := n+1) (some i))
  obtain ⟨v,i,k,r,s,a,le,rest⟩ := Timed.back (σ := σ) q h
  cases i with
  | none =>
    obtain ⟨u,p,b⟩ := carry a (σ := σ) (l := 0) (j := X n) ⟨_,z,.base⟩
    obtain ⟨_,w,f⟩ := expose ((steps_conv p.steps).symm.trans (steps_conv rest.steps)) h
    have count := (same_spine b w f).2
    rw [Nat.zero_add] at count
    subst k
    exact ⟨_,_,s,a,le⟩
  | some i =>
    have old : Spine (n := n+1) (some i) (σ (some i)) 0 := .base
    cases (same_spine (a.substitute (σ := σ) old) rest h).1

theorem split_six {c : T (n+2)} {p j : T (n+1)} (hp : Spine (X n) p 6)
    {t} (q : Timed (gate c p j) t l) (h : Spine (X n) t 6) :
    Conv (gate c p j) p ∨ ∃ v r, Timed j v r ∧ Spine (X n) v 6 ∧ r ≤ l := by
  let d := chain c p 7
  let σ := env p (put j d)
  obtain ⟨v,i,k,a,s,rest⟩ := trace (σ := σ) q.path h
  cases i with
  | none =>
    cases k with
    | zero =>
      cases s
      obtain ⟨r,u,b⟩ := remaining q h (a.substitute σ)
      obtain ⟨_,_,path,head,le⟩ := back_right (j := j) (right_path p a 7) u h
      exact .inr ⟨_,_,path,head,Nat.le_trans le b⟩
    | succ k =>
      left
      have hd := repeat_count p (c := c) (k := k+1) ⟨_,a,s⟩ 7
      unfold gate at *
      rw [expand] at q ⊢
      have large : 6 < (k+1)*7 := by
        rw [Nat.succ_mul]
        exact Nat.le_add_left 7 _
      exact six_only hp hd large q.path h
  | some i =>
    cases i with
    | none =>
      have e := (same_spine (s.substitute (σ := σ) hp) rest h).2
      have z : k = 0 := Nat.add_left_cancel (show 6 + k = 6 + 0 from e)
      subst k
      cases s
      exact .inl (steps_conv (a.substitute σ).steps)
    | some i =>
      have old : Spine (n := n+1) (some i) (σ (some (some i))) 0 := .base
      cases (same_spine (s.substitute (σ := σ) old) rest h).1

end FrontierResearch.PairTrace

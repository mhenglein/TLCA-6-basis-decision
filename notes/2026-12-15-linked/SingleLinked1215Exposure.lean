import SingleLinked1215Pulse

/-! Removing the last blocked argument and locating the exceptional unary heads. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


theorem paidTerminal {l' : List Raw} (no : ¬Earn N) (free : ¬Encounter N) (le : i+k≤N)
    (u : TakesEnd v (l++e) s p i) (eq : (l++e).length=s.length)
    (g : Band t r v l' s k) (rel : SameTail l l') (d : On rule t r m) :
    Pulse (stack (p ⋄ v) l) e (i+k) := by
  induction u with
  | step d' _ ih =>
    rw [Nat.add_right_comm]
    exact .step (stack_step (.left d') l) (ih (by omega))
  | @endBlock _ _ mid _ _ f h =>
    rw [Nat.add_right_comm]
    apply Pulse.step (stack_step fire l)
    obtain ⟨_,un,_⟩ := bandUnary g
    have active := bandOn g d
    have high := (upper no (by omega) f (along h active)).1
    have low := walkUpper no (by omega) h active
    have ne : mid.length≠s.length := fun len => unaryNoWalk ⟨_,_,h,len⟩ active un
    obtain ⟨rfl,rfl⟩ := tripleLeft un h (by omega)
    have top := (peaks no free).1 (by omega) f (.left active) (by omega)
    cases g with
    | one =>
      cases rel
      exact .regular ⟨_,_,_,_,by omega,top,.left active⟩
    | add cert _ g =>
      cases rel
      have fst := offLeft no free (by omega) top cert g d
      exact .regular ⟨_,_,_,_,by omega,fst,d⟩

theorem pulseThree {o b' : List Raw} {a' : Nat}
    (no : ¬Earn N) (free : ¬Encounter N) (le : i+j+(k+a')≤N)
    (u : Pass rule .u v (R y::R x::(l++e)) s i)
    (eq : (R y::R x::(l++e)).length=s.length)
    (v' : Peak y v s o j) (model : Model v y s o j)
    (head : Peak x y o b' k) (outer : Model y x o b' k)
    (g : Band t r x l b' a') (d : On rule t r m) :
    Pulse (stack (.u ⋄ v ⋄ R y ⋄ R x) l) e (i+j+(k+a')) := by
  obtain ⟨_,_,rfl,rfl,f,len⟩ := bareNeutral u eq
  obtain ⟨_,_,op,path,c,h⟩ := model
  rcases op with rfl|rfl
  · cases passesK h
    have lower := preBand no free (by omega) v' (pathStem path) (.add head outer g) d
    obtain ⟨_,un,_⟩ := bandUnary g
    have term := stackedEnd no (by omega) (modelHead outer) un f len (bandOn lower d)
    have pulse := paidTerminal no free (l:=R (R x)::l) (by omega) term len lower .cons d
    rw [Nat.add_right_comm _ 1,Nat.add_right_comm _ 1,Nat.add_assoc _ j]
    exact .step (stack_step fire l) pulse
  have hi := peakGain v'
  rw [List.length_cons] at hi
  exact (noModelU no free (by omega) h (by omega) head g d).elim

theorem pulseBare (no : ¬Earn N) (free : ¬Encounter N) (le : i+j≤N)
    (u : Pass rule .u v (l++e) s i) (eq : (l++e).length=s.length)
    (g : Band t r v l s j) (d : On rule t r m) :
    Pulse (stack (.u ⋄ v) l) e (i+j) := by
  have orig := g
  cases g with
  | one => exact .special (.bare u eq orig d)
  | add v' model upper =>
    cases upper with
    | one => exact .special (.one u eq orig d)
    | add head m' g =>
      rw [← Nat.add_assoc]
      exact pulseThree no free (by omega) u eq v' model head m' g d


theorem pulseNeutral (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (le : i+j≤N) (u : Pass rule p v (l++e) s i) (eq : (l++e).length=s.length)
    (g : Band t r v l s j) (d : On rule t r m) :
    Pulse (stack (p ⋄ v) l) e (i+j) := by
  induction i using Nat.strongRecOn generalizing p v e s l j with
  | ind i ih =>
    have orig := u
    generalize shape : l++e=ls at u
    cases casesPass u with
    | step a f =>
      subst ls
      rw [Nat.add_right_comm]
      exact .step (stack_step (.left a) _) (ih _ (by omega) (by omega) f eq g)
    | k | one =>
      apply False.elim
      rw [shape] at eq
      simp only [List.length_cons] at eq
      omega
    | u => exact pulseBare no free le orig eq g d
    | @inner c b _ _ mid _ n' k' f h =>
      subst ls
      have act := bandOn g d
      have a := (upper no (by omega) f (.right h act)).1
      have z := (upper no (by omega) h act).1
      rw [List.length_cons] at a
      rw [Nat.add_right_comm (n'+k') 1 j, Nat.add_assoc n' k' j]
      apply Pulse.step (stack_step fire l)
      by_cases hi : mid.length=s.length+1
      · have b' := (peaks no free).1 (by omega) h act hi
        have model := bandCanon no free (by omega) h hi g d
        exact ih _ (by omega) (l:=R v::l) (by omega) f
          (by simp only [List.cons_append,List.length_cons];omega)
          (.add b' (modeled model) g)
      have perm := Pending.neutral h (by omega) g d
      have peak := (peaks no free).1 (by omega) f (.right h act)
        (by rw [List.length_cons];omega)
      obtain ⟨_,eq',extend⟩ := paidPrefix no free quiet (by omega) peak perm
      rw [eq'] at h
      exact extend (ih _ (by omega) (by omega) h (eq' ▸ show mid.length=s.length by omega) g)
    | @endBlock c b _ _ _ _ _ _ f h =>
      subst ls
      exact paidTerminal no free (by omega) (.endBlock (a:=c) (b:=b) f h) eq g (tailItself l) d

theorem pulsePending (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (le : i≤N) (h : Pending l p s i) (eq : s=l++e) : Pulse (stack p l) e i := by
  induction h generalizing e with
  | neutral f len b act =>
    subst_vars
    exact pulseNeutral no free quiet le f len b act
  | applied _ ih =>
    subst_vars
    exact ih le rfl
  | prepaid f h ih =>
    subst_vars
    obtain ⟨_,eq',k⟩ := paidPrefix no free quiet le f h
    exact k (ih (by omega) eq')

theorem partialBand {xs ys : List Raw} (g : Band t r p l s n) (d : On rule t r m)
    (eq : l=xs++ys) :
    ∃ x e i j, i≤n ∧ Band x e p xs s i ∧ On rule x e j := by
  induction g generalizing xs with
  | one u c =>
    cases xs with
    | nil => exact ⟨_,_,_,_,Nat.le_refl _,.one u c,d⟩
    | cons => cases eq
  | add u c v ih =>
    cases xs with
    | nil => exact ⟨_,_,_,_,by omega,.one u (modelHead c),bandOn v d⟩
    | cons =>
      injection eq with h eq'
      obtain ⟨_,_,_,_,b,g,a⟩ := ih eq'
      subst_vars
      exact ⟨_,_,_,_,by omega,.add u c g,a⟩

theorem shortenPending {xs ys : List Raw} (g : Pending l p s n) (eq : l=xs++ys) :
    ∃ i, i≤n ∧ Pending xs p s i := by
  induction g generalizing xs with
  | neutral u a b h =>
    obtain ⟨_,_,_,_,le,g,d⟩ := partialBand b h eq
    exact ⟨_,by omega,.neutral u a g d⟩
  | @applied q z e l i v ih =>
    obtain ⟨_,le,k⟩ := ih (xs:=z::xs) (congrArg (List.cons z) eq)
    exact ⟨_,le,.applied k⟩
  | prepaid u _ ih =>
    obtain ⟨_,le,k⟩ := ih eq
    exact ⟨_,by omega,.prepaid u k⟩

theorem pendingPulse (no : ¬Earn N) (free : ¬Encounter N) (quiet : ¬Contact N)
    (le : i≤N) (h : Pending l p e i) : ∃ j, j≤i ∧ Pulse p e j := by
  obtain ⟨_,lt,w⟩ := shortenPending h (xs:=[]) (ys:=l) rfl
  exact ⟨_,lt,pulsePending no free quiet (by omega) w (e:=e) rfl⟩

end FrontierResearch.SingleLinked1215

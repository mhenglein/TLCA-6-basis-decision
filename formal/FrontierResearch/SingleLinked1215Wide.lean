import FrontierResearch.SingleLinked1215BandEnd

/-! A band above a slotted operator with one more applied argument. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}


open SingleRightFilter (Guard)

/-- The extra operand may change, but is present. Transport the
guard for that operand backwards across the maximal prefix. -/
theorem widePrefix (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j+k<N)
    (u : Peak y p (z::(l ++ w::e)) s i) (v : Pending t r l y s j) (tail : Tier t r k) :
    ∃ a o, s=l ++ a::o ∧ (Guard (stack y l ⋄ a) → Guard (stack (p ⋄ z) l ⋄ w)) := by
  induction i using Nat.strongRecOn generalizing p y z w l e s j with
  | ind i ih =>
    generalize shape : l ++ w::e = ls at u
    cases u with
    | step d g =>
      subst ls
      obtain ⟨_,_,eq,f⟩ := ih _ (by omega) (by omega) g v
      exact ⟨_,_,eq,fun x => .step (.left (stack_step (.left d) _)) (f x)⟩
    | k =>
      cases shape
      exact ⟨_,_,rfl,fun x => .step (.left (stack_step .k _)) x⟩
    | @u _ _ a' _ _ _ f h =>
      cases l with
      | nil =>
        cases shape
        obtain ⟨_,a⟩ := pendingOn v
        exact ⟨_,_,rfl,fun x => .step fire (maxGuard no free (by omega) f h.symm (.left a) x)⟩
      | cons x l =>
        cases shape
        obtain ⟨_,a⟩ := pendingOn v
        have b := (peaks no free).1 (by omega) f (.left a) (by rw [List.length_cons,h])
        obtain ⟨_,_,eq,g⟩ := ih _ (by omega) (by omega) b (.applied v)
        exact ⟨_,_,congrArg (List.cons a') eq,fun x => .step (.left (stack_step fire _)) (g x)⟩
    | @pair _ d b _ _ mid _ f h g len c =>
      subst ls
      have next := Pending.prepaid c v
      obtain ⟨_,a⟩ := pendingOn next
      have up := (peaks no free).1 (by omega) g a (by rw [List.length_cons,len])
      obtain ⟨_,_,eq₀,upper⟩ := ih _ (by omega) (by omega) up next
      rw [eq₀] at c
      obtain ⟨_,_,eq,lower⟩ := ih h (by omega) (by omega) c v
      exact ⟨_,_,eq,fun x => .step (.left (stack_step fire _)) (upper (lower x))⟩
    | lift g f =>
      exact (noExtended no free ⟨_,_,_,_,_,_,_,_,_,by omega,f,v,tail⟩).elim

/-- The list in the two-layer case begins with R(y), w.
The actual peak on v consumes w in the K model. In the U
model the receiver R(y) must use a terminal triple. -/
theorem wideTwo {o : List Raw} {c : Nat} (no : ¬Earn N) (free : ¬Encounter N)
    (quiet : Shield N) (slot : Slotted t)
    (lt : i+j+c+k<N)
    (next : ∀ {p a e s w i' j'}, i'+j'<i+j+c →
      Pass rule p a (w::e) s i' → (w::e).length=s.length →
      Band t r a [] s j' → Guard (p ⋄ a ⋄ w))
    (u : Pass rule .u v (R y::w::e) s i) (eq : (R y::w::e).length=s.length)
    (v' : Peak y v s o j) (model : Model v y s o j)
    (head : Peak t y o r c) (d : Path rule y (.k ⋄ t) ∨ Path rule y (.u ⋄ t))
    (tail : Tier t r k) :
    Guard (.u ⋄ v ⋄ R y ⋄ w) := by
  obtain ⟨_,_,rfl,rfl,f,len⟩ := bareNeutral u eq
  obtain ⟨_,_,op,path,c,h⟩ := model
  obtain ⟨_,a⟩ := tierOn tail
  rcases op with rfl|rfl
  · cases passesK h
    have lower := preBand no free (by omega) v' (pathStem path) (.one head d) a
    exact .step fire (next (by omega) f len lower)
  have joined := (peaks no free).2 (by omega) v' head a
  have term := slotTerminal no slot d f len free (j:=j+_) (by omega)
    ⟨_,_,_,_,Nat.le_refl _,joined,a⟩ ⟨_,_,a⟩
  exact .step fire (slotEnd no free quiet (by omega)
    (SingleSuffix.left path _) d term len joined tail)


theorem wideThree {o b' : List Raw} {a' c : Nat}
    (no : ¬Earn N) (free : ¬Encounter N) (lt : i+j+(c+a')+k<N)
    (u : Pass rule .u v (R y::R x::(l++w::e)) s i)
    (eq : (R y::R x::(l++w::e)).length=s.length)
    (v' : Peak y v s o j) (model : Model v y s o j)
    (head : Peak x y o b' c) (outer : Model y x o b' c)
    (g : Band t r x l b' a') (tail : Tier t r k) :
    Guard (stack (.u ⋄ v ⋄ R y ⋄ R x) l ⋄ w) := by
  obtain ⟨_,_,rfl,rfl,f,len⟩ := bareNeutral u eq
  obtain ⟨_,_,op,path,_,h⟩ := model
  obtain ⟨_,d⟩ := tierOn tail
  rcases op with rfl|rfl
  · cases passesK h
    have lower := preBand no free (by omega) v' (pathStem path) (.add head outer g) d
    obtain ⟨_,un,_⟩ := bandUnary g
    have term := stackedEnd no (by omega) (modelHead outer) un f len (bandOn lower d)
    exact .step (.left (stack_step fire l)) (wideTerminal no free
      (l:=R (R x)::l) (by omega) term len lower .cons tail)
  have hi := peakGain v'
  rw [List.length_cons] at hi
  exact (noModelU no free (by omega) h (by omega) head g d).elim

theorem wideNeutral (no : ¬Earn N) (free : ¬Encounter N) (quiet : Shield N)
    (slot : Slotted t) (lt : i+j+k<N)
    (u : Pass rule p v (l++w::e) s i) (eq : (l++w::e).length=s.length)
    (g : Band t r v l s j) (tail : Tier t r k) :
    Guard (stack (p ⋄ v) l ⋄ w) := by
  obtain ⟨_,d⟩ := tierOn tail
  generalize price : i+j=n
  induction n using Nat.strongRecOn generalizing p v e s l w i j with
  | ind n ih =>
    subst n
    have orig := u
    generalize shape : l++w::e=ls at u
    cases casesPass u with
    | step a f =>
      subst ls
      exact .step (.left (stack_step (.left a) _)) (ih _ (by omega) (by omega) f eq g rfl)
    | k | one =>
      apply False.elim
      rw [shape] at eq
      simp only [List.length_cons] at eq
      omega
    | u =>
      cases g with
      | one h => exact .left (peakGuard h)
      | add v' model lower =>
        cases lower with
        | one head d' =>
          apply wideTwo no free quiet slot (by omega) _ orig eq v' model head d' tail
          intro _ _ _ _ _ _ _ small f len g
          exact ih _ (by omega) (l:=[]) (by omega) f len g rfl
        | add head outer g =>
          exact wideThree no free (by omega) orig eq v' model head outer g tail
    | @inner c b _ _ mid _ n' k' f h =>
      subst ls
      have act := bandOn g d
      have a := (upper no (by omega) f (.right h act)).1
      have z := (upper no (by omega) h act).1
      rw [List.length_cons] at a
      apply Guard.step (.left (stack_step fire l))
      by_cases hi : mid.length=s.length+1
      · have b' := (peaks no free).1 (by omega) h act hi
        have model := bandCanon no free (by omega) h hi g d
        exact ih _ (by omega) (l:=R v::l) (by omega) f
          (by simp only [List.cons_append,List.length_cons];omega)
          (.add b' (modeled model) g) rfl
      have perm := Pending.neutral h (by omega) g d
      have top := (peaks no free).1 (by omega) f (.right h act)
        (by rw [List.length_cons];omega)
      obtain ⟨_,_,eq',back⟩ := widePrefix no free (by omega) top perm tail
      rw [eq'] at h
      exact back (ih _ (by omega) (by omega) h (eq' ▸ show mid.length=s.length by omega) g rfl)
    | @endBlock c b _ _ _ _ _ _ f h =>
      subst ls
      exact wideTerminal no free (by omega) (.endBlock (a:=c) (b:=b) f h) eq g (tailItself l) tail

end FrontierResearch.SingleLinked1215

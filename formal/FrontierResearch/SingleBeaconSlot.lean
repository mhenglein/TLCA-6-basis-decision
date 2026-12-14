import FrontierResearch.SingleBeaconList

/-! Program a sparse list of slots by extending an appender by three or
four arguments at a time. The positions are zero-based in the final call. -/
namespace FrontierResearch.SingleBeaconSlot
open SingleTrace SingleExtract SingleBeaconBase
open SingleMachine (arg pure)
open SingleOrbitBase (eval plug left applyK)
open SingleBeaconList (pass)
open SingleShape (Block)
open SingleStaged (pad)
local notation "K" => Raw.k
local notation "U" => Raw.u

def Gap (i j : Nat) : Prop := j = i+3 ∨ j = i+4 ∨ i+6 ≤ j

def Spaced : Nat → List (Nat × Raw) → Nat → Prop
  | i, [], s => i = s
  | i, (j,v)::req, s => Gap i j ∧ pure v ∧ Spaced j req s

theorem armCall (r : Block) (L y z : Raw) :
    E r (arm L y ⋄ z) (L ⋄ z ⋄ z ⋄ eval r z ⋄ (y ⋄ z) ⋄ z) :=
  (call r L (U ⋄ y) z).trans (fire r y (L ⋄ z) z)

variable {r : Block} {J C D v : Raw} {req more : List (Nat × Raw)} {i j n s : Nat}

/- At the intermediate stage the first five entries are still represented
by x J x. An extension puts its chosen value just before its final x. -/
def Built (r : Block) (J C : Raw) (i : Nat) (req : List (Nat × Raw)) : Prop :=
  pure C ∧ ∀ x, ∃ xs : List Raw, E r (C ⋄ x) (stack (x ⋄ J ⋄ x) xs) ∧
    xs.length + 3 = i ∧ ∀ j v, (j,v) ∈ req → xs[j-5]? = some v

theorem weaken (a : Built r J C i req) (h : ∀ p ∈ more, p ∈ req) :
    Built r J C i more := by
  refine ⟨a.1, fun x => ?_⟩
  obtain ⟨xs,g,w,f⟩ := a.2 x
  exact ⟨xs,g,w,fun j v e => f j v (h _ e)⟩

theorem keep {xs : List Raw} (a : xs[i]? = some v) (ys : List Raw) :
    (xs ++ ys)[i]? = some v := by
  induction xs generalizing i with
  | nil => cases a
  | cons x xs ih =>
    cases i with
    | zero => exact a
    | succ i => exact ih (i := i) a

theorem put (xs : List Raw) (v x : Raw) :
    (xs ++ [v,x])[xs.length]? = some v := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem extend (a : Built r J C i req) (p : pure D)
    (pre : Raw → List Raw) (w : ∀ x, (pre x).length = n)
    (b : ∀ x, E r (D ⋄ x) (stack (C ⋄ x) (pre x ++ [v,x]))) :
    Built r J D (i+n+2) ((i+n+2,v)::req) := by
  refine ⟨p, fun x => ?_⟩
  obtain ⟨xs,g,l,f⟩ := a.2 x
  refine ⟨(xs ++ pre x) ++ [v,x],?_,?_,?_⟩
  · rw [List.append_assoc,stack_append]
    exact (b x).trans (pass g _)
  · simp only [List.length_append,List.length_cons,List.length_nil,w]
    omega
  intro j z e
  rcases List.mem_cons.mp e with h | h
  · cases h
    rw [show i+n+2-5 = (xs ++ pre x).length by rw [List.length_append,w]; omega]
    exact put _ _ _
  exact keep (keep (f _ _ h) _) _

theorem three (a : Built r J C i req) (p : pure v) :
    Built r J (U ⋄ (K ⋄ v) ⋄ C) (i+3) ((i+3,v)::req) := by
  apply extend (n := 1) a (by simp [SingleMachine.pure,p,a.1])
    (fun x => [eval r x]) (fun _ => rfl)
  intro x
  apply (fire _ _ _ _).trans
  exact left (arg _ (applyK _ _ _)) _

theorem four (a : Built r J C i req) (p : pure v) :
    Built r J (W C (U ⋄ (K ⋄ v))) (i+4) ((i+4,v)::req) := by
  apply extend (n := 2) a (by simp [W,pad,SingleMachine.pure,p,a.1])
    (fun x => [x,eval r x]) (fun _ => rfl)
  intro x
  apply (call _ _ _ _).trans
  apply (fire _ _ _ _).trans
  exact left (arg _ (applyK _ _ _)) _

/- Eight is the one allowed large gap that cannot end with a three. -/
theorem place (a : Built r J C i req) (p : pure v) (d : Gap i j) :
    ∃ D, Built r J D j ((j,v)::req) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j = i+3
    · subst j; exact ⟨_,three a p⟩
    by_cases e : j = i+4
    · subst j; exact ⟨_,four a p⟩
    by_cases t : j = i+8
    · subst j
      have b : Built r J _ (i+4) req :=
        weaken (four a (v := K) rfl) (fun _ m => .tail _ m)
      exact ⟨_,four b p⟩
    unfold Gap at d
    have g : Gap i (j-3) := by unfold Gap; omega
    obtain ⟨D,b⟩ := ih (j-3) (by omega) g
    have c : Built r J D (j-3) req := weaken b (fun _ m => .tail _ m)
    exact ⟨_,by simpa only [show j-3+3 = j by omega] using three c p⟩

theorem fill (a : Built r J C i req) (d : Spaced i more s) :
    ∃ D, Built r J D s (more ++ req) := by
  induction more generalizing i C req with
  | nil =>
    rw [Spaced] at d
    subst s
    exact ⟨_,a⟩
  | cons t more ih =>
    obtain ⟨j,v⟩ := t
    rw [Spaced] at d
    obtain ⟨D,b⟩ := place a d.2.1 d.1
    obtain ⟨T,c⟩ := ih b d.2.2
    refine ⟨T,weaken c ?_⟩
    intro z m
    simp only [List.cons_append,List.mem_append,List.mem_cons] at m ⊢
    rcases m with e | e | e
    · exact .inr (.inl e)
    · exact .inl e
    · exact .inr (.inr e)

theorem initial (r : Block) {J : Raw} (p : pure J) : Built r J (A J) 3 [] := by
  refine ⟨by simp [A,SingleMachine.pure,p], fun x => ⟨[],?_,rfl,by simp⟩⟩
  apply (fire _ _ _ _).trans
  exact left (plug (applyK _ _ _) (applyK _ _ _)) _

theorem present (r : Block) {J B C : Raw} {req : List (Nat × Raw)} {s : Nat}
    (q : pure B) (b : Built r J C s req) :
    ∃ L, pure L ∧ ∀ y z, ∃ xs : List Raw,
      E r (arm L y ⋄ z) (stack z ((J::eval r J::B::J::(U ⋄ (K ⋄ B) ⋄ z)::xs) ++ [y ⋄ z,z])) ∧
      xs.length = s ∧ (∀ j v, (j,v) ∈ req → xs[j-5]? = some v) := by
  refine ⟨W (U ⋄ (K ⋄ B)) C,by simp [W,pad,SingleMachine.pure,q,b.1],fun y z => ?_⟩
  let x := U ⋄ (K ⋄ B) ⋄ z
  obtain ⟨xs,g,w,f⟩ := b.2 x
  have e : E r (x ⋄ J ⋄ x) (z ⋄ J ⋄ eval r J ⋄ B ⋄ J ⋄ x) := by
    apply (left (fire _ _ _ _) _).trans
    exact left (left (arg _ (applyK _ _ _)) _) _
  have l := (call r (U ⋄ (K ⋄ B)) C z).trans (left (g.trans (pass e xs)) z)
  refine ⟨xs ++ [z,z,eval r z],?_,by simpa using w,fun j v m => keep (f j v m) _⟩
  apply (armCall _ _ _ _).trans
  rw [stack_append]
  simp only [stack]
  rw [stack_append]
  exact left (left (left (left l _) _) _) _

theorem slots (r : Block) {J B : Raw} {req : List (Nat × Raw)} {s : Nat}
    (p : pure J) (q : pure B) (h : Spaced 3 req s) :
    ∃ L, pure L ∧ ∀ y z, ∃ xs : List Raw,
      E r (arm L y ⋄ z) (stack z ((J::eval r J::B::J::(U ⋄ (K ⋄ B) ⋄ z)::xs) ++ [y ⋄ z,z])) ∧
      xs.length = s ∧ (∀ j v, (j,v) ∈ req → xs[j-5]? = some v) := by
  obtain ⟨C,b⟩ := fill (initial r p) h
  rw [List.append_nil] at b
  exact present r q b

end FrontierResearch.SingleBeaconSlot

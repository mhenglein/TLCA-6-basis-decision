import FrontierResearch.SingleLinked1215Score

/-! A square cannot sustain activation through a closed cycle of receivers. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm
open TriadRows (Row)

variable {t a b p q v w x y z p' q' : Raw} {e : List Raw} {m n : Nat}

/-- An application with t at the far left, and first operand t or another
such application. All later arguments are arbitrary. -/
inductive Fall (t : Raw) : Raw → Prop
  | root : Fall t (Q t)
  | feed {x : Raw} : Fall t x → Fall t (t ⋄ x)
  | arg {x y : Raw} : Fall t x → Fall t (x ⋄ y)

/-- Replace zero or more whole copies of t by such applications. -/
inductive Mix (t : Raw) : Raw → Raw → Prop
  | same (v : Raw) : Mix t v v
  | put {x : Raw} : Fall t x → Mix t t x
  | fork {p q v w : Raw} : Mix t p q → Mix t v w → Mix t (p ⋄ v) (q ⋄ w)

theorem changed (v : Mix t p q) : p = q ∨ (p = t ∧ Fall t q) ∨ Below t p := by
  induction v with
  | same => exact .inl rfl
  | put h => exact .inr (.inl ⟨rfl,h⟩)
  | fork _ _ l r =>
    rcases l with rfl|⟨rfl,_⟩|h
    · rcases r with rfl|⟨rfl,_⟩|h
      · exact .inl rfl
      · exact .inr (.inr .right0)
      exact .inr (.inr (.right h))
    · exact .inr (.inr .left0)
    exact .inr (.inr (.left h))

theorem own (v : Mix t t p) : p=t ∨ Fall t p := by
  rcases changed v with e|⟨_,h⟩|h
  · exact .inl e.symm
  · exact .inr h
  exact (Nat.lt_irrefl _ (larger h)).elim

theorem forked (v : Mix t (p ⋄ a) p') :
    Fall t p' ∨ ∃ q b, p'=q ⋄ b ∧ Mix t p q ∧ Mix t a b := by
  cases v with
  | same => exact .inr ⟨_,_,rfl,.same _,.same _⟩
  | put h => exact .inl h
  | fork f g => exact .inr ⟨_,_,rfl,f,g⟩

theorem expansion (b : Fall t p) (v : Mix t p q) : Fall t q := by
  induction b generalizing q with
  | root =>
    rcases forked v with h | ⟨_,_,rfl,l,r⟩
    · exact h
    rcases own l with rfl|h
    · rcases own r with rfl|g
      · exact .root
      exact .feed g
    exact .arg h
  | feed _ ih =>
    rcases forked v with h | ⟨_,_,rfl,l,r⟩
    · exact h
    rcases own l with rfl|h
    · exact .feed (ih r)
    exact .arg h
  | arg _ ih =>
    rcases forked v with h | ⟨_,_,rfl,l,_⟩
    · exact h
    exact .arg (ih l)

theorem bareK (v : Mix t .k p) : p = .k ∨ Fall t p := by
  cases v with
  | same => exact .inl rfl
  | put h => exact .inr h

theorem bareU (v : Mix t .u p) : p = .u ∨ Fall t p := by
  cases v with
  | same => exact .inl rfl
  | put h => exact .inr h

theorem binary (v : Mix t (.u ⋄ a ⋄ b) p) :
    Fall t p ∨ ∃ x y, p = .u ⋄ x ⋄ y ∧ Mix t a x ∧ Mix t b y := by
  rcases forked v with h|⟨_,_,rfl,l,r⟩
  · exact .inl h
  rcases forked l with h|⟨_,_,rfl,k,z⟩
  · exact .inl (.arg h)
  rcases bareU k with rfl|h
  · exact .inr ⟨_,_,rfl,z,r⟩
  exact .inl (.arg (.arg h))

theorem mixedStep (d : Step rule p q) (v : Mix t p p') :
    Fall t p' ∨ ∃ q', Step rule p' q' ∧ Mix t q q' := by
  induction d generalizing p' with
  | left _ ih =>
    rcases forked v with h|⟨_,_,rfl,l,r⟩
    · exact .inl h
    rcases ih l with h|⟨_,s,g⟩
    · exact .inl (.arg h)
    exact .inr ⟨_,.left s,.fork g r⟩
  | k =>
    rcases forked v with h|⟨_,_,rfl,l,_⟩
    · exact .inl h
    rcases forked l with h|⟨_,_,rfl,k,z⟩
    · exact .inl (.arg h)
    rcases bareK k with rfl|h
    · exact .inr ⟨_,.k,z⟩
    exact .inl (.arg (.arg h))
  | u =>
    rcases forked v with h|⟨_,_,rfl,l,r⟩
    · exact .inl h
    rcases binary l with h|⟨_,_,rfl,f,g⟩
    · exact .inl (.arg h)
    exact .inr ⟨_,.u,.fork (.fork g (.fork f r)) (.fork r (.fork r r))⟩

theorem start (d : Step rule (Q t) q) (v : Mix t t x) :
    ∃ p, Step rule (t ⋄ x) p ∧ Mix t q p := by
  cases d with
  | left s => exact ⟨_,.left s,.fork (.same _) v⟩
  | k => exact ⟨_,.k,.same _⟩
  | u => exact ⟨_,.u,.fork (.fork (.same _) (.fork (.same _) v)) (.fork v (.fork v v))⟩

/-- A finite certificate that the next head is forced back into Fall
if the computation ever produces a bare name, for any supplied stack. -/
inductive Wall (t : Raw) : Raw → Prop
  | core {p : Raw} : Fall t p → Wall t p
  | arg {p a : Raw} : Wall t p → Wall t (p ⋄ a)
  | k {p : Raw} : Wall t p → Wall t (.k ⋄ p)
  | u {a b : Raw} : Wall t b → Wall t (.u ⋄ a ⋄ b)
  | step {p q : Raw} : Step rule p q → Wall t q → Wall t p

theorem spread (b : Wall t p) (v : Mix t p p') : Wall t p' := by
  induction b generalizing p' with
  | core h => exact .core (expansion h v)
  | arg _ ih =>
    rcases forked v with h|⟨_,_,rfl,l,_⟩
    · exact .core h
    exact .arg (ih l)
  | k _ ih =>
    rcases forked v with h|⟨_,_,rfl,l,r⟩
    · exact .core h
    rcases bareK l with rfl|h
    · exact .k (ih r)
    exact .core (.arg h)
  | u _ ih =>
    rcases binary v with h|⟨_,_,rfl,_,r⟩
    · exact .core h
    exact .u (ih r)
  | step s _ ih =>
    rcases mixedStep s v with h|⟨_,u,g⟩
    · exact .core h
    exact .step u (ih g)


theorem unfoldFall (c : Fall t p) :
    ∃ x e, Mix t t x ∧ p=stack (t ⋄ x) e := by
  induction c with
  | root => exact ⟨t,[],.same _,rfl⟩
  | feed h => exact ⟨_,[],.put h,rfl⟩
  | @arg v a _ ih =>
    obtain ⟨x,e,g,rfl⟩ := ih
    exact ⟨_,e++[a],g,by rw [stack_append];rfl⟩

theorem idleK (h : On rule (.k ⋄ t) [] n) : False := by
  rcases parts h with a|⟨_,_,_,_,p,_⟩
  · cases a
  cases p with | step d => cases d

theorem idleU (h : On rule (.u ⋄ a ⋄ t) [] n) : False := by
  rcases parts h with v|⟨_,_,_,_,p,_⟩
  · rcases parts v with w|⟨_,_,_,_,p,_⟩
    · cases w
    cases p with | step d => cases d
  cases p with | step d => exact nu d

/-- No successful activation, even with the supplied arguments packed
inside the source. The first step of Q t always consumes one unit. -/
theorem cycle (first : Step rule (Q t) q) (later : Wall t q)
    (b : Wall t p) (u : On rule (stack p e) [] n) : False := by
  induction n using Nat.strongRecOn generalizing p e with
  | ind n ih =>
    induction b generalizing e with
    | core v =>
      obtain ⟨x,s,h,rfl⟩ := unfoldFall v
      obtain ⟨_,d,g⟩ := start first h
      rw [← stack_append] at u
      obtain ⟨_,rfl,a⟩ := take (stack_step d _) u
      exact ih _ (by omega) (spread later g) a
    | @arg v a _ same => exact same (e:=a::e) u
    | k w _ =>
      cases e with
      | nil => exact idleK u
      | cons _ l =>
        obtain ⟨_,rfl,a⟩ := take (stack_step .k l) u
        exact ih _ (by omega) w a
    | u w _ =>
      cases e with
      | nil => exact idleU u
      | cons _ l =>
        obtain ⟨_,rfl,a⟩ := take (stack_step fire l) u
        exact ih _ (by omega) (.arg (.arg w)) a
    | step s w _ =>
      obtain ⟨_,rfl,a⟩ := take (stack_step s _) u
      exact ih _ (by omega) w a

def Sealed (t : Raw) := ∃ q, Step rule (Q t) q ∧ Wall t q

theorem dark (b : Sealed t) (v : Fall t p) : ¬ Live rule p := by
  rintro ⟨_,_,u⟩
  obtain ⟨_,d,l⟩ := b
  exact cycle d l (.core v) (SingleTwinSim.pack u)

theorem wrap (s : Path rule p q) (b : Wall t q) : Wall t p := by
  induction s with
  | done => exact b
  | more m _ ih => exact .step m (ih b)

theorem receiverLoop (s : Path rule (Q t) (.u ⋄ a ⋄ R t)) : Sealed t := by
  generalize eq : Raw.u ⋄ a ⋄ R t = q at s
  cases s with
  | done =>
    have h := Raw.ap.inj eq
    have d : Below t (R t) := .left0
    exact False.elim ((Nat.ne_of_lt (larger d)) (congrArg sizeOf h.2.symm))
  | more d u =>
    subst q
    exact ⟨_,d,wrap u (.u (.core (.feed .root)))⟩

theorem blocked (b : Sealed t) {s r : List Raw} {i j : Nat}
    (h : Pass rule t (Q t) e s i) (g : Pass rule t t s r j)
    (a : On rule t r n) : False :=
  dark b (.feed .root) ⟨_,_,.right h (.right g a)⟩


/-- This holds for a live body as well. The discarded argument is arbitrary. -/
theorem universalU (a : Raw) : Sealed (.u ⋄ a ⋄ .u) :=
  ⟨_,fire,.u (.core (.feed .root))⟩

/-- Live at the input level, but its square cannot activate at all. -/
theorem liveLoop :
    ∃ t, Live rule t ∧ Sealed t ∧ ¬ Live rule (Q t) := by
  let a : Raw := .k ⋄ (.k ⋄ X)
  let z : Raw := .k ⋄ .k
  let t : Raw := .u ⋄ a ⋄ .u
  have h : Sealed t := universalU a
  refine ⟨t,?_,h,dark h .root⟩
  have u : On rule (stack t [z,.k]) [] 6 := by
    apply SingleFollow.push (.left fire)
    apply SingleFollow.push fire
    apply SingleFollow.push (.left (.left .k))
    apply SingleFollow.push .k
    apply SingleFollow.push (.left .k)
    apply SingleFollow.push .k
    exact .hit rfl
  exact ⟨_,_,inside u (by simp [Every,old,z])⟩


/-- Putting Q(t) only in the first slot of U would be unsound. -/
theorem wrongSlot (t : Raw) :
    On rule (Raw.u ⋄ Q t ⋄ (.k ⋄ (.k ⋄ X)) ⋄ .k) [] 3 := by
  apply SingleFollow.push fire
  apply SingleFollow.push (.left .k)
  apply SingleFollow.push .k
  exact .hit rfl

end FrontierResearch.SingleLinked1215

import FrontierResearch.SingleEnding
import FrontierResearch.SingleOpen

/-! Separate a possible bare F from a unary X target. Eventual head F and a head X with two or more operands are stable under every further application. -/
namespace FrontierResearch.SingleValid
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleHead (Later Hit later_ap later_step)
open SingleStation (Network)
open SingleReturn (turn)

def Large (c : Row) (p : Raw) :=
  ∃ h a b, Path c p (h ⋄ a ⋄ b) ∧ startsX h

def Avoids (c : Row) (p : Raw) := ¬ Path c p X ∧ ¬ Path c p .u

inductive Valid (c : Row) : Raw → Prop
  | name : Valid c (.name i)
  | k : Valid c .k
  | u : Valid c .u
  | late : Later c p → Valid c p
  | big : Large c p → Valid c p
  | ap : Valid c p → Valid c q → (Path c q F → Avoids c p) → Valid c (p ⋄ q)

theorem stable (m : Step c p q) (h : Large c p) : Large c q := by
  obtain ⟨x,y,z,v,e⟩ := h
  cases v with
  | done => exact (stuck m e).elim
  | more s t => cases SingleSuffix.unique s m;exact ⟨_,_,_,t,e⟩

theorem falseBig (t : Partial p) (v : Large c p) : False := by
  obtain ⟨_,_,_,e,a⟩ := v
  cases t with
  | k | u => cases e with | more m _ => cases m
  | k1 | u1 => cases e with | more m _ => cases m with | left j => cases j
  | u2 =>
    cases e with
    | done => contradiction
    | more m _ => cases m with | left j => cases j with | left f => cases f

theorem noF (t : Partial p) (v : Path c p F) : False := by
  cases t with
  | k | u => cases v with | more m _ => cases m
  | k1 | u1 => cases v with | more m _ => cases m with | left j => cases j
  | u2 => cases v with | more m _ => cases m with | left j => cases j with | left f => cases f

theorem notF (m : Path c p q) (h : Partial q) (v : Path c p F) : False := by
  induction m with
  | done => exact noF h v
  | more e _ ih =>
    cases v with
    | done => cases e
    | more f t => cases SingleSuffix.unique e f; exact ih h t

theorem onX (m : Path c p X) : ¬ Path c p F := by
  intro v
  have h := preserve (P := SingleHead.Hit c) (fun s => (SingleHead.hit_step s).mp)
    m ⟨_,v,rfl⟩
  exact SingleHead.no_hit (p := X) rfl h

theorem noLater (s : Network) (a : Raw) (v : Later s.c (.u ⋄ a)) : False := by
  have e := (later_step (SingleStation.action s a X X)).mp (later_ap (later_ap v X) X)
  exact SingleHead.no_later (remains (p := X) _ rfl) e

theorem first (s : Network) (v : Valid s.c (.u ⋄ a)) : Valid s.c a ∧ ¬ Path s.c a F := by
  cases v with
  | late h => exact (noLater s _ h).elim
  | big h => exact (falseBig .u1 h).elim
  | ap _ t g => exact ⟨t,fun v => (g v).2 .done⟩

theorem apply (a : Valid c p) (b : Valid c q) (z : ¬ Path c q F) : Valid c (p ⋄ q) :=
  .ap a b (fun h => (z h).elim)

theorem select (a : Valid c (.k ⋄ p)) (q : Raw) : Valid c p := by
  cases a with
  | big h => exact (falseBig .k1 h).elim
  | late h => exact .late ((later_step .k).mp (later_ap h q))
  | ap _ t _ => exact t

def Preserves (s : Network) := ∀ {a b z}, Valid s.c a → (¬ Path s.c a F) →
    Valid s.c b → Valid s.c z → ¬¬ Valid s.c (run a b z s.c)

theorem keep (s : Network) (ok : Preserves s) (m : Step s.c p q) (v : Valid s.c p) :
    ¬¬ Valid s.c q := by
  intro no
  induction m with
  | left m ih =>
    cases v with
    | late g => exact no (.late ((later_step (.left m)).mp g))
    | big g => exact no (.big (stable (.left m) g))
    | ap v w b =>
      apply ih v
      intro d
      exact no (.ap d w (fun u => ⟨fun h => (b u).1 (.more m h),fun h => (b u).2 (.more m h)⟩))
  | @k p q =>
    cases v with
    | late g => exact no (.late ((later_step .k).mp g))
    | big g => exact no (.big (stable .k g))
    | ap t _ _ => exact no (select t q)
  | @u a b z =>
    cases v with
    | late g => exact no (.late ((later_step .u).mp g))
    | big g => exact no (.big (stable .u g))
    | ap t hz _ =>
      cases t with
      | late g => exact no (.late ((later_step .u).mp (later_ap g z)))
      | big g => exact (falseBig .u2 g).elim
      | ap p q _ => exact ok (first s p).1 (first s p).2 q hz no

theorem converge (h : Path c p t) (x : startsX t) (r : Path c p y) : Path c y t := by
  induction r with
  | done => exact h
  | more e _ ih =>
    cases h with
    | done => exact (stuck e x).elim
    | more f v => cases SingleSuffix.unique e f; exact ih v

theorem invert (h : Valid c (X ⋄ q)) : Valid c q ∧ ¬ Path c q F := by
  cases h with
  | late v => exact (SingleHead.no_later (p := X ⋄ q) rfl v).elim
  | big v =>
    obtain ⟨_,_,_,p,_⟩ := v
    cases p with | more e _ => cases e with | left m => cases m
  | ap _ v f => exact ⟨v,fun e => (f e).1 .done⟩

def fresh : Raw → Prop
  | .k | .u => True
  | .name i => i = none
  | p ⋄ q => fresh p ∧ fresh q

theorem run_fresh (c : Row) (ha : fresh a) (hb : fresh b) (hz : fresh z) :
    fresh (run a b z c) := by
  induction c with
  | leaf i => match i with
    | none => exact hz
    | some none => exact hb
    | some (some none) => exact ha
  | fork _ _ f g => exact ⟨f,g⟩

theorem step_fresh (s : Step c p q) (h : fresh p) : fresh q := by
  induction s with
  | k => exact h.1.2
  | u => exact run_fresh c h.1.1.2 h.1.2 h.2
  | left _ ih => exact ⟨ih h.1,h.2⟩

theorem valid (h : fresh p) : Valid c p := by
  induction p with
  | name => exact .name
  | k => exact .k
  | u => exact .u
  | ap _ _ f g => exact apply (f h.1) (g h.2) (fun e => nomatch preserve step_fresh e h.2)

theorem pure (h : SingleStore.closed p) : fresh p := by
  induction p with
  | name => contradiction
  | k | u => trivial
  | ap _ _ f g => exact ⟨f h.1,g h.2⟩

open T
open LastBlock (basis)
open SingleYield (lift)

theorem closed (s : Network) (ok : Preserves s) : ¬ Represents (basis s.c) turn := by
  rintro ⟨u,b,e⟩
  let t := var (n := 2) none ⬝ var (some none)
  obtain ⟨p,hp,r⟩ := SingleStore.pure_tree b
  have d := Cancel.conv_substitute e (n := 2) Empty.elim
  rw [← r] at d
  let f := interp s.c F
  let x := interp s.c X
  have a : Conv (interp s.c (p ⋄ F ⋄ X)) (x ⬝ f) :=
    (Conv.ap (Conv.ap d (.refl f)) (.refl x)).trans
      ((Conv.ap (Conv.beta (lam t) f Empty.elim) (.refl x)).trans
        (Conv.beta t x (cons f Empty.elim)))
  obtain ⟨q,m,v⟩ := unary a
  have h : Avoids s.c p := by
    constructor
    · exact fun k => preserve step_old k (SingleVisible.plain hp) rfl
    intro k
    have g := converge m rfl (lift k [F,X])
    change Path _ (.u ⋄ F ⋄ X) _ at g
    cases g with | more e _ => cases e with | left j => cases j with | left l => cases l
  have j := Valid.ap (valid (pure hp)) .name (fun _ => h) (q := F)
  exact SingleSuffix.persist (keep s ok) m (apply j .name (onX .done)) (fun w => (invert w).2 (bare v))

def older (c : Row) (_ : V 2) := interp c X

theorem raw {p : T 2} (e : Consume.Tree (basis c) p) :
    ∃ q, fresh q ∧ interp c q = sub (older c) p := by
  induction e with
  | name => exact ⟨X,rfl,rfl⟩
  | @atom r mem =>
    erw [Parallel.sub_sub]
    have eq : (fun i : V 0 => sub (older c) (Empty.elim i)) = Empty.elim := by funext i; cases i
    rw [eq]
    obtain ⟨p,h,v⟩ := SingleStore.pure_tree (.atom mem)
    exact ⟨p,pure h,v⟩
  | ap _ _ x y =>
    obtain ⟨a,o,e⟩ := x
    obtain ⟨b,v,t⟩ := y
    exact ⟨_,show fresh (a ⋄ b) from ⟨o,v⟩,by rw [interp,e,t];rfl⟩

theorem composition (s : Network) (ok : Preserves s) : ¬ SingleOpen.Composition s.c := by
  rintro ⟨_,b,e⟩
  obtain ⟨p,h,r⟩ := raw b
  let f := interp s.c F
  let x := interp s.c X
  have d := Cancel.conv_substitute e (cons f (older s.c))
  rw [SingleOpen.instantiate,← r] at d
  change Conv (interp s.c (p ⋄ F)) (x ⬝ (x ⬝ f)) at d
  obtain ⟨q,m,v⟩ := unary d
  obtain ⟨t,n,u⟩ := unary v
  have j : Avoids s.c p := by
    constructor
    · intro k
      have g := converge m rfl (lift k [F])
      change Path _ (X ⋄ F) _ at g
      cases g with
      | done => cases n with | more a _ => cases a
      | more a _ => cases a with | left l => cases l
    intro k
    have g := converge m rfl (lift k [F])
    change Path _ (.u ⋄ F) _ at g
    cases g with | more a _ => cases a with | left l => cases l
  apply SingleSuffix.persist (keep s ok) m (.ap (valid h) .name (fun _ => j))
  intro w
  exact SingleSuffix.persist (keep s ok) n (invert w).1 (fun a => (invert a).2 (bare u))

end FrontierResearch.SingleValid

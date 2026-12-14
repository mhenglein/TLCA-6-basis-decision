import FrontierResearch.SingleOneLayer

/-! Use delayed exchange on each selector. Packaging a fixed number of extra operands before choosing the receiving term prevents a circular parameter choice. -/
namespace FrontierResearch.SingleOnePass
open T SingleWire SingleLength SingleSpelling
open SingleSeries (pad iter)

open SingleWord (Word)
open SingleWordStock (U)
open SingleWordLoad (load)
variable {s : Spec}

open SingleWordChain (Known controls)
open SingleWordPeel (Pass Supply)
open SingleOneTail (Route base term)
open SingleOneLayer (Pick)
variable {f g : T 3 → T 3}

def Feed (s : Spec) (f : T 3 → T 3) :=
  ∃ i, 1 ≤ i ∧ ∀ {p}, Known s p →
    ∃ q, Known s q ∧ ∀ x, Added (p ⬝ f x) i (q ⬝ x)

def Free (s : Spec) (f : T 3 → T 3) := ∀ l, Pass s f l

theorem feeder (s : Spec) : Feed s (term s s.w) :=
  ⟨R s,Nat.succ_pos _,fun o => ⟨_,allowed (old_u _) o,give s (U s) _⟩⟩

theorem pack (v : Supply s) (h : Free s f) : Feed s f := by
  refine ⟨_,SingleWordPeel.positive s,?_⟩
  intro p o
  obtain ⟨q,e,t⟩ := h 0 o
  obtain ⟨b,w,r⟩ := SingleWordPeel.pack v e
  exact ⟨b,w,fun x => SingleTail.shift (t (.same (.refl _))) (r x)⟩

theorem take (a : Added p (i+j) y) : ∃ x, Added p i x ∧ Added x j y := by
  induction j generalizing y with
  | zero => exact ⟨_,a,.same (.refl _)⟩
  | succ j ih =>
    cases a with
    | push a h =>
      obtain ⟨x,b,v⟩ := ih a
      exact ⟨x,b,.push v h⟩

def Selects (f g : T 3 → T 3) (b l : Nat) :=
  ∀ x p y, Added (f x ⬝ pad b p) l y → Conv y (p ⬝ g x)

theorem lower (v : Supply s) (h : Feed s f) (e : Selects f g b j) (d : j ≤ 1) :
    Free s g := by
  obtain ⟨i,u,r⟩ := h
  intro l p o
  obtain ⟨c,k,w⟩ := v.flip (i+l-j) (SingleSeries.old_pad b o)
  obtain ⟨q,a,t⟩ := r k
  refine ⟨q,a,fun {x y} m => ?_⟩
  have f := merge (t x) m
  rw [show i+l = i+l-j+j by omega] at f
  obtain ⟨z,n,j⟩ := take f
  exact e x p y (SingleTail.shift (w n) j)

theorem tree (h : s.m=1) (v : Supply s) (e : Route a w) (d : Feed s (term s w)) :
    Free s (base s a) ∧ Feed s (fun x => U s ⬝ base s a x) := by
  have head (f : T 3 → T 3) (d : Feed s (fun x => U s ⬝ f x)) :
      Free s f := by
    apply lower v d (b := M s) (j := 1) _ (Nat.le_refl _)
    intro x p y t
    cases t with
    | push l r => exact r.trans ((Conv.ap (zero l) (.refl _)).trans (select s _ _ _))
  induction e with
  | start | resume => exact ⟨head _ d,d⟩
  | single _ ih => exact ih (pack v (head _ d))
  | @both a w r ih =>
    obtain ⟨b,e⟩ := SingleOneLayer.both h r
    exact ih (pack v (lower v d (b := b) (j := 0) e (Nat.zero_le _)))

theorem chain (e : Free s f) (u : ∀ x, Added x t (f x))
    (h : Free s (fun x => g (f x))) (j : Nat) :
    ∃ b : T 3 → T 3, (∀ x, Added x ((j+1)*t) (b x)) ∧ Free s (fun x => g (b x)) := by
  induction j with
  | zero => rw [Nat.one_mul];exact ⟨_,u,h⟩
  | succ j ih =>
    obtain ⟨b,a,p⟩ := ih
    rw [Nat.succ_mul,Nat.add_comm]
    refine ⟨fun x => b (f x),fun x => merge (u x) (a _),?_⟩
    intro l d o
    obtain ⟨q,z,r⟩ := p 0 o
    obtain ⟨y,i,k⟩ := e l z
    exact ⟨y,i,fun n => (k n).trans (r (.same (.refl _)))⟩

theorem recover (v : Supply s) (e : Free s f) (u : ∀ x, Added x t (f x))
    (h : Free s (fun x => g (f x))) (pres : ∀ {a b}, Conv a b → Conv (g a) (g b)) :
    Free s g := by
  obtain ⟨b,a,p⟩ := chain e u h (J s-1)
  have j : 1 ≤ J s := positive _
  rw [show J s-1+1=J s by omega] at a
  intro l z o
  obtain ⟨q,d,r⟩ := p (controls s+l) o
  obtain ⟨y,i,k⟩ := v.pack t d
  refine ⟨y,i,fun {x w} m => ?_⟩
  have eq := zero (cancel (J s*t) 0 (a (pad (J s*t) x)))
  exact (r (merge (k x) m)).trans (.ap (.refl _) (pres eq))

theorem recoverBoth (h : s.m = 1) (a : SingleHot.HasD s.w) (v : Supply s) (e : Route o s.w) :
    Free s id ∧ Free s (fun x => U s ⬝ x) := by
  obtain ⟨g,i,r,p⟩ := tree h v e (feeder s)
  obtain ⟨t,u⟩ := SingleOneTail.appends h a o
  have z : Free s id := recover v g u g (fun e => e)
  refine ⟨z,recover v g u ?_ (fun e => .ap (.refl _) e)⟩
  intro l b w
  obtain ⟨c,m,k⟩ := z (i+l) w
  obtain ⟨q,j,n⟩ := p m
  exact ⟨q,j,fun t => k (merge (n _) t)⟩

theorem compose (v : Supply s) (b : 2 ≤ J s)
    (e : Free s id) (u : Free s (fun x => U s ⬝ x)) {f g : T 3}
    (hf : Known s f) (hg : Known s g) :
    ∃ p, Known s p ∧ ∀ x, Conv (p ⬝ x) (f ⬝ (g ⬝ x)) := by
  obtain ⟨q,m,r⟩ := e (J s+D s-2) hg
  obtain ⟨a,o,h⟩ := SingleWordOpen.flip (v.flip 0) (SingleSeries.old_pad (M s) m)
  obtain ⟨c,d,t⟩ := e (R s) hf
  obtain ⟨p,l,k⟩ := u 0 (allowed o d)
  refine ⟨p,l,fun x => ?_⟩
  have y := SingleWordOpen.beginning h (U s ⬝ x) s.w
  rw [show lefts s.w+rights s.w-1 = J s+D s-2+1 by unfold J D at *;omega] at y
  obtain ⟨z,j⟩ := strip y
  have a' := r (SingleTail.shift (select s x q z) j)
  have b' := t (give s a c (U s ⬝ x))
  exact (k (.same (.refl _))).trans (b'.trans (.ap (.refl _) a'))

theorem complete (v : Supply s) (b : 2 ≤ J s)
    (p : Free s id ∧ Free s (fun x => U s ⬝ x)) : Complete (LastBlock.basis (row s)) := by
  have f : Known s Cancel.f := ⟨_,Consume.Tree.name (d := 2) none,rfl⟩
  have g : Known s Cancel.g := ⟨_,Consume.Tree.name (d := 2) (some none),rfl⟩
  apply (SingleUniform.two_tests _).mpr
  constructor
  · obtain ⟨_,⟨a,l,rfl⟩,k⟩ := SingleWordOpen.flip (v.flip 0) f
    exact ⟨_,l,k _⟩
  · obtain ⟨_,⟨a,l,rfl⟩,k⟩ := compose v b p.1 p.2 f g
    exact ⟨_,l,k _⟩

end FrontierResearch.SingleOnePass

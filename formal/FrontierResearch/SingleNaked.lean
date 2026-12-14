import FrontierResearch.SingleBare

/-! When the word has no strictly positive score, a bare hit either has no extra operands, or the operator reduces to K or U. First isolate the U test as a premise. -/
namespace FrontierResearch.SingleNaked
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleVisible (Eqn eqn switch)
open SingleWord SingleStation SingleBare
open SingleShape (Block dot)

def Cold (c : Row) (p : Raw) := ∀ l, Every old l → Path c (stack p l) X → False

def Kind (c : Row) (p : Raw) (l : List Raw) := Path c p .k ∨ Path c p .u ∨ l = []

theorem guard (s : Network) (y : Raw) : Dead s.c (stack .k (supply s X y)) := by
  intro e h
  obtain ⟨l,t,q,a,b⟩ := first s X y
  rw [q] at h
  cases t with
  | nil => simp at a
  | cons x t =>
    rw [List.length_cons] at b
    rw [← stack_append,List.cons_append,List.cons_append,stack,stack] at h
    have m : Path s.c (.k ⋄ stack X l ⋄ x) (stack X l) := .more .k .done
    have g := switch (eqn m) h
    rw [← stack_append] at g
    have u := congrArg List.length (noArgs g)
    rw [List.length_append,List.length_append,List.length_nil] at u
    omega

theorem badU (s : Network) (g : Path s.c a .k) (l : List Raw) :
    ¬ Path s.c (stack (.u ⋄ X ⋄ a) l) X := by
  intro h
  cases l with
  | nil => exact noEmpty .u2 h
  | cons y t =>
    have m := switch (eqn (Path.more (action s X a y) .done)) (l := t) h
    exact guard s y t (switch (SingleVisible.lift (eqn g) _) m)

theorem frozen (w : Word) (b : Bad w) (d : Cold c (form .u X w))
    (v : old a) (e : Can c (a ⋄ X) n)
    (j : Can c (form a X w) n)
    (h : ∀ l i, i ≤ n → Every old l → End c (stack (a ⋄ X) l) i → Kind c a l) :
    Path c a .k ∧ Eqn c (form a X w) X := by
  obtain ⟨l,i,g,u,t⟩ := e
  obtain ⟨z,k,oz,_,r⟩ := j
  have p := path r
  rcases h l i u g t with q | q | q
  · have a1 := SingleBare.congr (z := X) (eqn q) w
    rcases ifK c w with v | ⟨x,f,m⟩
    · exact (v z (switch a1 p)).elim
    · cases b x f
      exact ⟨q,a1.trans m⟩
  · exact (d z oz (switch (SingleBare.congr (eqn q) w) p)).elim
  · subst l
    rcases ifIdentity v (path t) w with r | ⟨_,x,f⟩
    · exact (r z p).elim
    · cases b (x+1) f

theorem tail (s : Network) (n : Nat) (v : old a) (y : old p)
    (u : Every old l) (d : Path s.c a .k)
    (g : Eqn s.c q X) (t : End s.c (stack (p ⋄ q) (a :: l)) n)
    (h : ∀ i, i ≤ n → End s.c (stack (p ⋄ X) (a :: l)) i → Kind s.c p (a :: l)) : l = [] := by
  obtain ⟨i,b,m⟩ := freeze t g y (push v u)
  rcases h i b m with e | e | e
  · have w := switch (SingleVisible.left (eqn e) X) (path m)
    exact noArgs (switch (l := l) (eqn (Path.more (Step.k (p := X) (q := a)) .done)) w)
  · exact (badU s d l (switch (SingleVisible.left (SingleVisible.left (eqn e) X) a)
      (l := l) (path m))).elim
  · contradiction

theorem visible (ps ts : List Block) (w : Word) (b : Bad w)
    (d : Cold (rule ps w ts) (form .u X w)) (p : Raw) (l : List Raw)
    (v : old p) (u : Every old l) (e : End (rule ps w ts) (stack (p ⋄ X) l) n) :
    Kind (rule ps w ts) p l := by
  let s := net ps w ts
  induction n using Nat.strongRecOn generalizing p l with
  | ind n ih =>
    rcases classify s.c p with ⟨_,_,a⟩ | ⟨q,a⟩ | tag
    · exact (SingleVisible.inert a e).elim
    · obtain ⟨i,rfl,t⟩ := SingleVisible.drop (.left a) e
      rcases ih i (Nat.lt_succ_self _) q l (step_old a v) u t with h | h | h
      · exact .inl (.more a h)
      · exact .inr (.inl (.more a h))
      · exact .inr (.inr h)
    cases tag with
    | k => exact .inl .done
    | k1 =>
      obtain ⟨_,_,h⟩ := SingleVisible.drop .k e
      exact (SingleVisible.none_old (path h) v.2 u).elim
    | u => exact .inr (.inl .done)
    | @u1 a =>
      cases l with
      | nil => exact .inr (.inr rfl)
      | cons x l =>
        have h := switch (eqn (Path.more (action s a X x) .done)) (l := l) (path e)
        rw [← stack_append] at h
        have r := congrArg List.length (noArgs h)
        rw [List.length_append,length,List.length_nil] at r
        exfalso;omega
    | @u2 a f =>
      obtain ⟨i,rfl,t⟩ := SingleVisible.drop (s.move a f X) e
      rw [← stack_append] at t
      have ha := v.1.2
      have hp := SingleNetwork.unmarked v.2 (s.leading ha)
      have g := SingleNetwork.join (s.trailing ha) u
      have vv := push ha g
      have m : End s.c (stack (stack f (s.before a) ⋄ form a X w) (a :: (s.after a ++ l))) i := t
      have get {q} (o : Store q (form a X w)) : Can s.c q i :=
        SingleExtract.extract m (apply_old (.ap (.plain hp) o) vv)
      obtain ⟨r,z⟩ := frozen w b d ha (get (mark w ha)) (get .source)
        (fun l j y f h => ih j (by omega) _ _ ha f h)
      have emp := tail s i ha hp g r z m (fun j y h => ih j (by omega) _ _ hp vv h)
      exact .inr (.inr (List.append_eq_nil_iff.mp emp).2)

theorem blocked (ps ts : List Block) (w : Word) (b : Bad w)
    (d : Cold (rule ps w ts) (form .u X w)) : ¬ Complete (LastBlock.basis (rule ps w ts)) := by
  intro h
  obtain ⟨p,q,u⟩ := SingleVisible.need h
  obtain ⟨i,t⟩ := count (u F F)
  have o : old F := by intro g;cases g
  rcases visible ps ts w b d p [F,F] q (push o (push o (nil _))) t with r | r | r
  · have v := switch (SingleVisible.left (eqn r) X) (l := [F,F]) (u F F)
    exact SingleVisible.applied (l := []) (switch (l := [F])
      (eqn (Path.more (Step.k (p := X) (q := F)) .done)) v)
  · let s := net ps w ts
    have v := switch (SingleVisible.left (eqn r) X) (l := [F,F]) (u F F)
    have m := switch (l := []) (eqn (Path.more (action s X F F) .done)) v
    have a : Path s.c (stack F (supply s X F)) X := m
    obtain ⟨_,m1⟩ := count a
    obtain ⟨_,z⟩ := SingleSeen.neutralStack (i := some none) .base (supply s X F)
    cases SingleFreeze.falseHead z (SingleSeen.neutral z (SingleSeen.bare m1))
  · contradiction

end FrontierResearch.SingleNaked

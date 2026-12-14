import FrontierResearch.SingleDepth

/-! Read a raw projection test in both directions. Although all inert
inputs use the same raw name X, they may stand for different lambda
terms. Every needed abstraction will come from an exposed primitive. -/
namespace FrontierResearch.SingleProbe
open T SingleTrace SingleWire
open SingleHead (add)
open TriadRows (Row)
open LastBlock (basis)
open SingleSeries (pad)
open SingleDepth (target)

def Test (c : Row) (d : Nat) := ∃ p, SingleStore.closed p ∧ Path c (add (p ⋄ F) d) F

theorem forward (h : Represents (basis c) (target d)) : Test c d := by
  obtain ⟨t,b,g⟩ := h
  obtain ⟨p,hp,e⟩ := SingleStore.pure_tree b
  have v := Cancel.conv_substitute g (n := 2) Empty.elim
  rw [← e] at v
  have w := Conv.beta (pad d (var (n := 1) none)) (interp c F) Empty.elim
  rw [SingleDepth.subst] at w
  refine ⟨p,hp,bare ?_⟩
  suffices ∀ i q, Conv (interp c q) (pad i (interp c F)) →
      Conv (interp c (add q i)) (interp c F) from
    this d _ ((Conv.ap v (.refl _)).trans w)
  intro i
  induction i with
  | zero => exact fun _ h => h
  | succ i ih =>
    intro q h
    exact ih (q ⋄ X) ((Conv.ap h (.refl _)).trans (k_two _ _))

theorem neutral_stuck (a : Neutral i p n) (s : Step c p q) : False := by
  induction a generalizing q with
  | base => cases s
  | arg h ih =>
    cases s with
    | left m => exact ih m
    | k => cases h with | arg b => cases b
    | u => cases h with | arg b => cases b with | arg m => cases m

theorem add_inert (p : Raw) (z : Raw) (n : Nat) : add (p ⋄ z) n ≠ F := by
  induction n generalizing p z with
  | zero => intro e; cases e
  | succ n ih => exact ih _ _

theorem cross (s : Path c (add (p ⋄ z) d) F) : ∃ v, Path c p v ∧ Partial v := by
  generalize e : add (p ⋄ z) d = t at s
  generalize l : F = y at s
  induction s generalizing p with
  | done => exact (add_inert _ _ _ (e.trans l.symm)).elim
  | @more t w _ m r ih =>
    subst t
    rcases classify c p with ⟨i,n,a⟩ | ⟨q,v⟩ | a
    · have carry {p} {n : Nat} (h : Neutral i p n) (j : Nat) (a : Raw) :
          Neutral i (add (p ⋄ a) j) (n+1+j) := by
        induction j generalizing p n a with
        | zero => exact .arg h
        | succ j f =>
          rw [add,show n+1+(j+1) = n+1+1+j by omega]
          exact f (.arg h) _
      exact (neutral_stuck (carry a d z) m).elim
    · have eq := SingleSuffix.unique (SingleHead.add_step (.left (r := z) v) d) m
      obtain ⟨v',u,t⟩ := ih eq l
      exact ⟨_,.more v u,t⟩
    · exact ⟨_,.done,a⟩

/-- A different expression may fill each inert leaf. -/
inductive Matches (c : Row) (f : T n) : Raw → T n → Prop
  | x {t} : Matches c f X t
  | f : Matches c f F f
  | k : Matches c f .k k
  | u : Matches c f .u (u c)
  | ap {p q a b} : Matches c f p a → Matches c f q b → Matches c f (p ⋄ q) (a ⬝ b)

variable {a b f x y z : T n}

theorem shift (h : Matches c f p a) : Matches c (wk f) p (wk a) := by
  induction h with
  | x => exact .x
  | f => exact .f
  | k => exact .k
  | u => unfold u; rw [RankOpen.closed]; exact .u
  | ap _ _ m r => exact .ap m r

theorem replace (ha : Matches c f p a) (hb : Matches c f q b) (hx : Matches c f w x)
    (d : Row) : Matches c f (run p q w d) (sub (cons x (cons b (cons a Empty.elim))) d.term) := by
  induction d with
  | leaf i => match i with
    | none => exact hx
    | some none => exact hb
    | some (some none) => exact ha
  | fork _ _ m r => exact .ap m r

theorem move (m : Step c p q) (h : Matches c f p a) :
    ∃ b, Matches c f q b ∧ Conv a b := by
  induction m generalizing a with
  | left _ ih =>
    cases h with
    | ap a b =>
      obtain ⟨_,v,t⟩ := ih a
      exact ⟨_,.ap v b,.ap t (.refl _)⟩
  | k =>
    cases h with
    | ap t _ => cases t with | ap tag h => cases tag; exact ⟨_,h,k_two _ _⟩
  | u =>
    cases h with
    | ap t x =>
      cases t with
      | ap e b =>
        cases e with
        | ap tag a =>
          cases tag
          exact ⟨_,replace a b x c,(Conv.ap (RankPack.two c.term _ _) (.refl _)).trans
            (Conv.beta c.term _ _)⟩

theorem moves (s : Path c p q) (h : Matches c f p a) :
    ∃ b, Matches c f q b ∧ Conv a b := by
  induction s generalizing a with
  | done => exact ⟨_,h,.refl _⟩
  | more m _ ih =>
    obtain ⟨_,v,t⟩ := move m h
    obtain ⟨_,r,w⟩ := ih v
    exact ⟨_,r,t.trans w⟩

theorem exposes (h : Matches c f p a) (part : Partial p) : ∃ v, Conv a (lam v) := by
  cases part with
  | k => cases h; exact ⟨_,.refl _⟩
  | u => cases h; exact ⟨_,.refl _⟩
  | k1 => cases h with | ap tag _ => cases tag; exact ⟨_,k_one _⟩
  | u1 => cases h with | ap tag _ => cases tag; exact ⟨_,Conv.beta (lam (lam c.term)) _ Empty.elim⟩
  | u2 =>
    cases h with
    | ap t _ => cases t with | ap tag _ => cases tag; exact ⟨_,RankPack.two _ _ _⟩

theorem close {t : T (n+1)} (s : Path c (add (p ⋄ w) d) F) (h : Matches c f p a)
    (eq : Conv (wk a ⬝ var none) t) : Conv a (lam t) := by
  obtain ⟨_,v,b⟩ := cross s
  obtain ⟨_,m,r⟩ := moves v h
  obtain ⟨q,e⟩ := exposes m b
  have c := r.trans e
  have z := Cancel.conv_substitute c (fun i : V n => var (n := n+1) (some i))
  erw [sub_renaming (n := n+1) a some,sub_renaming (n := n+1) (lam q) some] at z
  have x : Conv (wk a ⬝ var none) q := (Conv.ap z (.refl _)).trans (open_lam _)
  exact c.trans (.lam (x.symm.trans eq))

theorem action (s : Path c (add p d) F) (h : Matches c f p a) : Conv a (pad d f) := by
  induction d generalizing n p with
  | zero =>
    obtain ⟨_,b,e⟩ := moves s h
    cases b
    exact e
  | succ d ih =>
    have q := ih (p := p ⋄ X) s (Matches.ap (shift h) (Matches.x (t := var (n := n+1) none)))
    have same (j : Nat) : wk (pad j f) = pad j (wk f) := by
      induction j with
      | zero => rfl
      | succ j t => rw [SingleSeries.pad_succ,SingleSeries.pad_succ]; exact congrArg (T.ap k) t
    rw [← same] at q
    exact (close (w := X) (d := d) s h q).trans (k_one _).symm

theorem make (c : Row) (h : SingleStore.closed p) :
    ∃ a : T 0, Built (basis c) a ∧ ∀ {n} {f : T n}, Matches c f p (sub Empty.elim a) := by
  induction p with
  | name => contradiction
  | k => exact ⟨_,.atom (.tail _ (.head _)),fun {_ _} => .k⟩
  | u => exact ⟨_,.atom (.head _),fun {_ _} => .u⟩
  | ap _ _ r t =>
    obtain ⟨_,g,p⟩ := r h.1
    obtain ⟨_,b,q⟩ := t h.2
    exact ⟨_,.ap g b,fun {_ _} => .ap p q⟩

theorem exact_test (c : Row) (d : Nat) : Represents (basis c) (target d) ↔ Test c d := by
  refine ⟨forward,?_⟩
  rintro ⟨p,h,s⟩
  obtain ⟨a,b,t⟩ := make c h
  have same : sub (n := 0) Empty.elim a = a := by
    have e : (Empty.elim : V 0 → T 0) = fun i : V 0 => var (n := 0) (id i) := by funext i; cases i
    rw [e,sub_renaming,ren_id]
  have e := action s (Matches.ap (t (f := var (n := 1) none)) .f)
  rw [← RankOpen.closed a 0,same] at e
  have m := t (f := (k : T 0))
  rw [same] at m
  exact ⟨_,b,close s m e⟩

end FrontierResearch.SingleProbe

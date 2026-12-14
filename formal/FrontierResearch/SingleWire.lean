import FrontierResearch.SingleIterate

/-! Work under one binder. Older terms are actual weakenings of trees.
The final constructor must expose a lambda before the argument is supplied. -/
namespace FrontierResearch.SingleWire
open T Consume
open TriadRows (Row)
open LastBlock (basis)

def u (c : Row) : T n := sub Empty.elim (Rule.term ⟨3,c⟩)

def Old (c : Row) (p : T (n+1)) := ∃ q : T n, Tree (basis c) q ∧ wk q = p

def Exposes (c : Row) (p : T (n+1)) :=
  ∃ q : T n, Tree (basis c) q ∧ wk q = p ∧ ∃ t, Conv q (lam t)

variable {c : Row} {p q : T (n+1)}

theorem old_k (c : Row) : Old c (k : T (n+1)) := ⟨k,.atom (.tail _ (.head _)),rfl⟩

theorem old_u (c : Row) : Old c (u c : T (n+1)) :=
  ⟨u c,.atom (.head _),RankOpen.closed _ _⟩

theorem old_ap (h : Old c p) (d : Old c q) : Old c (p ⬝ q) := by
  obtain ⟨a,f,rfl⟩ := h
  obtain ⟨b,g,rfl⟩ := d
  exact ⟨_,.ap f g,rfl⟩

theorem expose_u (h : Old c p) (d : Old c q) : Exposes c (u c ⬝ p ⬝ q) := by
  obtain ⟨a,f,rfl⟩ := h
  obtain ⟨b,g,rfl⟩ := d
  refine ⟨u c ⬝ a ⬝ b,.ap (.ap (.atom (.head _)) f) g,?_,_,RankPack.two c.term a b⟩
  change wk (u c) ⬝ wk a ⬝ wk b = _
  unfold u
  rw [RankOpen.closed]

theorem close_under (e : Exposes c p) (a : Conv (p ⬝ var none) q) :
    ∃ w, Tree (basis c) w ∧ Conv w (lam q) := by
  obtain ⟨v,t,rfl,b,h⟩ := e
  have r := Cancel.conv_substitute h (fun i : V n => var (n := n+1) (some i))
  erw [sub_renaming (n := n+1) v some,sub_renaming (n := n+1) (lam b) some] at r
  have d : Conv (wk v ⬝ var none) b := (Conv.ap r (.refl _)).trans (open_lam _)
  exact ⟨_,t,h.trans (.lam (d.symm.trans a))⟩

inductive Context (c : Row) : (T (n+1) → T (n+1)) → Prop
  | hole : Context c (fun x => x)
  | left {p f} : Old c p → Context c f → Context c (fun x => p ⬝ f x)
  | right {p f} : Old c p → Context c f → Context c (fun x => f x ⬝ p)

theorem plug (h : Context c f) (a : Old c p) : Old c (f p) := by
  induction h with
  | hole => exact a
  | left hp _ ih => exact old_ap hp ih
  | right hp _ ih => exact old_ap ih hp

theorem nest (h : Context c f) (a : Context c g) : Context c (fun x => f (g x)) := by
  induction h with
  | hole => exact a
  | left hp _ ih => exact .left hp ih
  | right hp _ ih => exact .right hp ih

/-- Only the first slot of composition needs a one-hole implementation. -/
structure Tools (c : Row) (n : Nat) where
  ident : T (n+1)
  flip : T (n+1) → T (n+1)
  compose : T (n+1) → T (n+1) → T (n+1)
  keep : Old c ident
  flip_old : ∀ {a}, Old c a → Old c (flip a)
  linear : ∀ {b}, Old c b → Context c (fun a => compose a b)
  open_body : ∀ {a b}, Old c a → Old c b → Exposes c (compose a b)
  identity : ∀ x, Conv (ident ⬝ x) x
  exchange : ∀ a x, Conv (flip a ⬝ x) (x ⬝ a)
  after : ∀ a b x, Conv (compose a b ⬝ x) (a ⬝ (b ⬝ x))

theorem abstract_one (w : Tools c n) {f : T (n+1) → T (n+1)} (h : Context c f) :
    ∃ a, Old c a ∧ ∀ x, Conv (a ⬝ x) (f x) := by
  induction h with
  | hole => exact ⟨_,w.keep,w.identity⟩
  | @left p f hp _ ih =>
    obtain ⟨b,hb,act⟩ := ih
    exact ⟨_,plug (w.linear hb) hp, fun x => (w.after p b x).trans (.ap (.refl _) (act x))⟩
  | @right p f hp _ ih =>
    obtain ⟨b,hb,act⟩ := ih
    exact ⟨_,plug (w.linear hb) (w.flip_old hp), fun x =>
      (w.after (w.flip p) b x).trans ((w.exchange p _).trans (.ap (act x) (.refl _)))⟩

/-- A concrete copy test. The second copy comes with one K in front. -/
def Copies (c : Row) := ∀ {n} {b : T (n+1)}, Old c b → ∃ d, Old c d ∧
  ∀ z, Conv (u c ⬝ (k ⬝ z) ⬝ d ⬝ k) (b ⬝ z ⬝ (k ⬝ z))

theorem enough (build : ∀ n, Nonempty (Tools c n)) (copy : Copies c) :
    Complete (basis c) := by
  apply RankOpen.enough (.tail _ (.head _))
  intro n f g tf tg
  obtain ⟨w⟩ := build n
  have hf : Old c (wk f) := ⟨_,tf,rfl⟩
  have hg : Old c (wk g) := ⟨_,tg,rfl⟩
  have hk : Old c (k : T (n+1)) := old_k c
  let d := w.compose (wk g) (w.flip k)
  have hd := plug (w.linear (w.flip_old hk)) hg
  obtain ⟨b,hb,ab⟩ := abstract_one w (nest (w.linear hd) (.left hf .hole))
  obtain ⟨e,he,ce⟩ := copy hb
  obtain ⟨v,hv,av⟩ := abstract_one w
    (.right hk (.right he (.left (old_u c) (.left hk .hole))))
  apply close_under (w.open_body hv w.keep)
  let x := var (n := n+1) none
  have r : Conv (d ⬝ (k ⬝ x)) (wk g ⬝ x) :=
    (w.after _ _ _).trans (.ap (.refl _) ((w.exchange _ _).trans (k_two _ _)))
  exact (w.after v w.ident x).trans ((Conv.ap (.refl _) (w.identity x)).trans
    ((av x).trans ((ce x).trans ((Conv.ap (ab x) (.refl _)).trans
      ((w.after _ d _).trans (.ap (.refl _) r))))))

end FrontierResearch.SingleWire

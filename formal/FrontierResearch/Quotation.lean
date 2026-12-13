import FrontierResearch.Bracket

/-! Structural quotation of closed SK trees. Re-quoting operates only
on supplied syntax. No inspection of an arbitrary SK value is needed. -/
namespace FrontierResearch.Quotation
open Diagonal Bracket Bracket.E

def left : CL := fn3 (v 2)
def right : CL := fn3 (v 1)
def nodeBody : E 5 :=
  v 0 ⊚ (v 4 ⊚ v 2 ⊚ v 1 ⊚ v 0) ⊚ (v 3 ⊚ v 2 ⊚ v 1 ⊚ v 0)
def node := fn5 nodeBody

def tree : CL → CL
  | .k => left
  | .s => right
  | .ap f x => node ⋄ tree f ⋄ tree x

def fold (kc sc a : CL) : CL → CL
  | .k => kc
  | .s => sc
  | .ap f x => a ⋄ fold kc sc a f ⋄ fold kc sc a x

theorem read (m kc sc a : CL) : Eqv (tree m ⋄ kc ⋄ sc ⋄ a) (fold kc sc a m) := by
  induction m with
  | k => exact beta3 (v 2) kc sc a
  | s => exact beta3 (v 1) kc sc a
  | ap f x hf hx =>
    exact (beta5 nodeBody (tree f) (tree x) kc sc a).trans (.ap (.ap (.refl a) hf) hx)

/-- A map on syntax whose result is produced by one closed SK tree. -/
def Good (f : CL → CL) : Prop := ∃ t, ∀ m, Eqv (t ⋄ tree m) (f m)

theorem constant (u : CL) : Good (fun _ => u) :=
  ⟨CL.k ⋄ u, fun m => Eqv.k_rule u (tree m)⟩

theorem Good.ap {f g} (hf : Good f) (hg : Good g) : Good (fun m => f m ⋄ g m) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨CL.s ⋄ a ⋄ b, fun m => (Eqv.s_rule a b _).trans (.ap (ha m) (hb m))⟩

theorem identity : Good tree := ⟨clI, fun m => cl_i (tree m)⟩

theorem recursor {k s a} (hk : Good k) (hs : Good s) (ha : Good a) :
    Good (fun m => fold (k m) (s m) (a m) m) := by
  obtain ⟨b,h⟩ := ((identity.ap hk).ap hs).ap ha
  exact ⟨b, fun m => (h m).trans (read m _ _ _)⟩

def doubleNode := fn2 (lit node ⊚ (lit node ⊚ lit (tree node) ⊚ v 1) ⊚ v 0)

theorem twice (m : CL) :
    Eqv (fold (tree left) (tree right) doubleNode m) (tree (tree m)) := by
  induction m with
  | k | s => exact .refl _
  | ap f x hf hx =>
    let l := fold (tree left) (tree right) doubleNode f
    let r := fold (tree left) (tree right) doubleNode x
    have p : Eqv (doubleNode ⋄ l ⋄ r) (node ⋄ (node ⋄ tree node ⋄ l) ⋄ r) :=
      beta2 (lit node ⊚ (lit node ⊚ lit (tree node) ⊚ v 1) ⊚ v 0) l r
    exact p.trans (.ap (.ap (.refl node) (.ap (.refl _) hf)) hx)

theorem quoted : Good (fun m => tree (tree m)) := by
  obtain ⟨d,h⟩ := recursor (constant (tree left)) (constant (tree right))
    (constant doubleNode)
  exact ⟨d, fun m => (h m).trans (twice m)⟩

/-- Diagonalize against any SK computation on syntax that reverses
the zero and one cases. -/
theorem diagonal {P : CL → Prop} (sep : Separates P) {f : CL → CL} (hf : Good f)
    (yes : ∀ m, P m → Eqv (f m) (numeral 1))
    (no : ∀ m, ¬ P m → Eqv (f m) (numeral 0)) : False := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨a,ha⟩ := (constant d).ap (((constant node).ap identity).ap quoted)
  let m := a ⋄ tree a
  have eq : Eqv m (f m) := (ha a).trans (hd m)
  have hn : ¬ P m := fun h => sep.2 (eq.trans (yes m h)) h
  exact hn (sep.1 (eq.trans (no m hn)))

end FrontierResearch.Quotation

import FrontierResearch.SingleArbitrary1215Heads

/-! All three tests use the same earlier input. The walk follows just one
occurrence, even if surrounding reductions make many copies. -/
namespace FrontierResearch.SingleArbitrary1215
open SingleTrace SingleExtract SingleFollow
open TriadRows (Row kr gr hole)
open LastBlock (basis)

variable {c d f : Row} {a b p q t z : Raw} {e r s : List Raw} {i : V 3} {n m : Nat}

inductive Covers (h : Row) : Row → Prop
  | hit : Covers h h
  | prev (j : V 2) : Covers h (.leaf (some j))
  | ap {p q : Row} : Covers h p → Covers h q → Covers h (.fork p q)

theorem noEntry (hd : SingleStack.absent d) (w : Walk c a b z d thd e r n) : False := by
  induction d generalizing e n with
  | leaf i => cases w; contradiction
  | fork _ _ ih jh =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp hd
    cases w with
    | left y => exact ih u y
    | right _ y => exact jh v y

theorem selectWalk (cv : Covers f d) (w : Walk c a b z d thd e r n) :
    ∃ l j, j ≤ n ∧ Walk c a b z f thd l r j := by
  induction cv generalizing n e with
  | hit => exact ⟨_,n,Nat.le_refl _,w⟩
  | prev => cases w
  | ap _ _ ih jh =>
    cases w with
    | left y => exact ih y
    | right _ y =>
      obtain ⟨l,j,le,a⟩ := jh y
      exact ⟨l,j,Nat.le_trans le (Nat.le_add_left _ _),a⟩

theorem takeLeft (h : SingleStack.absent f) (w : Walk c a b z (.fork d f) thd e r n) :
    Walk c a b z d thd (run a b z f :: e) r n := by
  cases w with
  | left y => exact y
  | right _ y => exact (noEntry h y).elim

theorem takeRight (h : SingleStack.absent d) (w : Walk c a b z (.fork d f) thd e r n) :
    ∃ l j o, n=j+o ∧ Pass c (run a b z d) (run a b z f) e l j ∧ Walk c a b z f thd l r o := by
  cases w with
  | left y => exact (noEntry h y).elim
  | right v y => exact ⟨_,_,_,rfl,v,y⟩

theorem dropRaw (h : Path c p .k) (a b : Raw) :
    Path c (p ⋄ a ⋄ b) a :=
  chain (onStack h [a,b]) (.more .k .done)

theorem fourthRaw (shape : Shape c) (h : Path c p .k) (g : Path c q .u)
    (a b : Raw) : Path c (q ⋄ a ⋄ (p ⋄ (p ⋄ (p ⋄ p))) ⋄ b) a := by
  let y := p ⋄ (p ⋄ (p ⋄ p))
  obtain ⟨v,j,l,st⟩ := out shape a y b
  refine chain (onStack g [a,y,b]) (.more st ?_)
  exact chain (onStack (dropRaw h _ v) [y,j,a,l])
    (chain (onStack (dropRaw h _ y) [j,a,l])
      (chain (onStack (dropRaw h _ j) [a,l]) (dropRaw h a l)))

def protect (k g h p : Row) : Row :=
  let w := Body.fork (Body.fork k hole) k
  let tag := Body.fork k (Body.fork k (Body.fork k k))
  let v := Body.fork (Body.fork (Body.fork g w) tag) h
  .fork (.fork p v) g

theorem exitEmpty (hz : Path c z X) (v : Walk c a b z f thd e [] n)
    (h : Path c (run a b z f) X) : e = [] :=
  suffixEmpty h (chain (walkPath v) hz)

theorem forceAll {k g h y : Row} (shape : Shape c)
    (hk : SingleStack.absent k) (hg : SingleStack.absent g)
    (hh : SingleStack.absent h) (hy : SingleStack.absent y)
    (inside : Covers (protect k g h y) c) (ok : Returns c) :
    ∃ a t z, Path c (run a t z k) .k ∧ Path c (run a t z g) .u ∧ Path c (run a t z y) .k := by
  apply leastEntry (entryExists ok)
  rintro N low ⟨a,t,z,e,zX,view⟩
  obtain ⟨l,j,le,u⟩ := selectWalk inside view
  obtain ⟨l₁,m₁,n₁,rfl,yPass,v⟩ := takeRight hy (takeLeft hg u)
  have tag : SingleStack.absent (.fork k (.fork k (.fork k k))) := by
    simp only [SingleStack.absent,hk,Bool.and_self]
  obtain ⟨l₂,m₂,n₂,rfl,gPass,w⟩ := takeRight hg (takeLeft tag (takeLeft hh v))
  obtain ⟨l₃,m₃,n₃,rfl,kPass,x⟩ := takeRight hk (takeLeft hk w)
  cases x
  have kPath := oneTest shape zX low kPass id (by omega)
  have wPath := chain (dropRaw kPath z (run a t z k)) zX
  cases exitEmpty zX w wPath
  have gPath := twoTest shape wPath low gPass (by omega)
  have vPath := chain (fourthRaw shape kPath gPath
    (run a t z (.fork (.fork k hole) k)) (run a t z h)) wPath
  cases exitEmpty zX v vPath
  exact ⟨a,t,z,kPath,gPath,oneTest shape vPath low yPass (fun _ => gPath) (by omega)⟩

end FrontierResearch.SingleArbitrary1215

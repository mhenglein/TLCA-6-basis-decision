import FrontierResearch.First1215Heads

/-! All three tests use the same earlier input. The walk follows just one
occurrence, even if surrounding reductions make many copies. -/
namespace FrontierResearch.First1215
open SingleTrace SingleExtract SingleFollow
open TriadRows (Row kr gr hole)
open LastBlock (basis)

variable {c d f : Row} {a b p q t z : Raw} {e r s : List Raw} {i : V 3} {n m : Nat}

open SingleArbitrary1215 (chain onStack Returns entryExists leastEntry selectWalk Covers
  takeLeft takeRight dropRaw exitEmpty)

theorem fifthRaw (shape : Shape c) (h : Path c p .k) (g : Path c q .u)
    (a b : Raw) : Path c (q ⋄ a ⋄ (p ⋄ (p ⋄ (p ⋄ (p ⋄ p)))) ⋄ b) a := by
  let v₁ := p ⋄ p
  let v₂ := p ⋄ v₁
  let v₃ := p ⋄ v₂
  let v₄ := p ⋄ v₃
  obtain ⟨v,j,l,st⟩ := out shape a v₄ b
  refine chain (onStack g [a,v₄,b]) (.more st ?_)
  exact chain (onStack (dropRaw h v₃ a) [a,v,j,a,l])
    (chain (onStack (dropRaw h v₂ a) [v,j,a,l])
      (chain (onStack (dropRaw h v₁ v) [j,a,l])
        (chain (onStack (dropRaw h p j) [a,l]) (dropRaw h a l))))

def protect (k g h p : Row) : Row :=
  let w := Body.fork (Body.fork k hole) k
  let tag := Body.fork k (Body.fork k (Body.fork k (Body.fork k k)))
  let v := Body.fork (Body.fork (Body.fork g w) tag) h
  .fork (.fork p v) g

theorem forceAll {k g h y : Row} (shape : Shape c)
    (hk : SingleStack.absent k) (hg : SingleStack.absent g)
    (hh : SingleStack.absent h) (hy : SingleStack.absent y)
    (inside : Covers (protect k g h y) c) (ok : Returns c) :
    ∃ a t z, Path c (run a t z k) .k ∧ Path c (run a t z g) .u ∧ Path c (run a t z y) .k := by
  apply leastEntry (entryExists ok)
  rintro N low ⟨a,t,z,e,zX,view⟩
  obtain ⟨l,j,le,u⟩ := selectWalk inside view
  obtain ⟨l₁,m₁,n₁,rfl,yPass,v⟩ := takeRight hy (takeLeft hg u)
  have tag : SingleStack.absent (.fork k (.fork k (.fork k (.fork k k)))) := by
    simp only [SingleStack.absent,hk,Bool.and_self]
  obtain ⟨l₂,m₂,n₂,rfl,gPass,w⟩ := takeRight hg (takeLeft tag (takeLeft hh v))
  obtain ⟨l₃,m₃,n₃,rfl,kPass,x⟩ := takeRight hk (takeLeft hk w)
  cases x
  have kPath := oneTest shape zX low kPass id (by omega)
  have wPath := chain (dropRaw kPath z (run a t z k)) zX
  cases exitEmpty zX w wPath
  have gPath := twoTest shape wPath low gPass (by omega)
  have vPath := chain (fifthRaw shape kPath gPath
    (run a t z (.fork (.fork k hole) k)) (run a t z h)) wPath
  cases exitEmpty zX v vPath
  exact ⟨a,t,z,kPath,gPath,oneTest shape vPath low yPass (fun _ => gPath) (by omega)⟩

end FrontierResearch.First1215

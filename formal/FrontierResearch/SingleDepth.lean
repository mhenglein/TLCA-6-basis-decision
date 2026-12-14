import FrontierResearch.SingleMany

/-! A single closed projection as a supply of wrappers under a binder.
The converse direction of the final criterion starts with a closed
representative, with no beta-eta identification. -/
namespace FrontierResearch.SingleDepth
open T SingleWire SingleLength SingleMany
open SingleSeries (pad list iter)
open TriadRows (Row)
open LastBlock (basis)

def target (d : Nat) : T 0 := lam (pad d (var none))

def Has (c : Row) (n d : Nat) := ∃ a : T (n+1), Old c a ∧ Wraps a d

theorem subst (σ : V d → T n) (i : Nat) (x : T d) :
    sub σ (pad i x) = pad i (sub σ x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [SingleSeries.pad_succ,sub,ih]; rfl

theorem supply (h : Represents (basis c) (target d)) (n : Nat) : Has c n d := by
  obtain ⟨a,g,e⟩ := h
  have t : Old c (sub (n := n+1) Empty.elim a) :=
    ⟨_,Consume.from_closed g,RankOpen.closed _ n⟩
  refine ⟨_,t,fun z => ?_⟩
  have p := Cancel.conv_substitute e (n := n+1) Empty.elim
  have b := Conv.beta (pad d (var (n := 1) none)) z Empty.elim
  rw [subst] at b
  exact (Conv.ap p (.refl z)).trans b

theorem start (c : Row) (n : Nat) : Has c n 1 := ⟨_,old_k _,simple_k _⟩

theorem grow {a b : T (n+1)} (ha : Wraps a d) (hb : Wraps b t) (z : T (n+1))
    (eq : j*d + t = (r+1) + i) : Conv (call m j r a b ⬝ z) (pad i z) := by
  have q := (Conv.ap (.refl b) (nested ha z j)).trans (hb _)
  rw [← pad_add,Nat.add_comm t,eq] at q
  exact (run _ _ _ _ _ _).trans ((carry q a (r+1)).trans (remove (r+1) i (operands _ _ _)))

theorem increase (a : Has (rule m j r) n d) (b : Has (rule m j r) n t)
    (eq : j*d + t = (r+1) + i) : Has (rule m j r) n i := by
  obtain ⟨a,p,g⟩ := a
  obtain ⟨b,q,f⟩ := b
  exact ⟨_,old_call p q,fun z => grow g f z eq⟩

end FrontierResearch.SingleDepth

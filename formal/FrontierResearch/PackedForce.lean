import FrontierResearch.PackedProbe

/-! First recover tests on actual trees. Minimize the cost of the
two calls to G together. Each new trial uses t t as its first argument. -/
namespace FrontierResearch.PackedForce
open T Parallel Head Consume Counts PackedProbe
open TriadRows (Env Row g e)
open RankPack (fields)
open PackedSwitch (input body run rightArgs leftArgs)
open Force (Passes)

def Six (r : Row) := ∀ W : V 2 → T 2, Spine (n := 3) none (sub (liftSub W) r.term) 6

theorem saved {B : List Rule} {W : V 2 → T 2} (h : ∀ i, Tree B (W i)) (i : V 2) :
    Tree B (rightArgs (W e) (W g) i) := by
  match i with
  | none => exact h g
  | some none => exact .ap (h e) (h e)

theorem first {r a : Row} (hp : Six r)
    (complete : Complete (input r (checker a))) :
    Guard.Solves (input r (checker a)) (rows a) := by
  let B := input r (checker a)
  let u := body r (checker a)
  have kind : ∀ {m} (d : Body (m+1)), (⟨m+1,d⟩ : Rule) ∈ B →
      Omits d ∨ Heads d ∨ (⟨m+1,d⟩ : Rule) = ⟨3,u⟩ := by
    intro m d mem
    rcases List.mem_cons.mp mem with hj | rest
    · exact .inr (.inr hj)
    have hk := List.mem_singleton.mp rest
    unfold K at hk
    cases hk
    exact .inl True.intro
  obtain ⟨W,trees,eq⟩ := distinguished (b := body r (checker a)) complete kind
  rw [Guard.give_lift,run,Pair.combine] at eq
  have ok := PairShield.force_right (hp _) eq
  rw [checker,RankPack.packed,← Guard.give_lift] at ok
  have hk : K ∈ B := .tail _ (.head _)
  let U := fields (rightArgs (W e) (W g))
  let as := Amplify.seven (rows a)
  change Conv (Guard.run U (Guard.layer as)) _ at ok
  rw [Guard.layer_run] at ok
  have passed := Cancel.extract ok
  refine ⟨fun i => sub Guard.shut (U (Guard.old i)),
    fun _ => Guard.close_tree hk (RankPack.tree (saved trees) _), ?_⟩
  intro v mem
  have many : v ∈ as := List.mem_flatMap.mpr ⟨v,mem,List.mem_replicate.mpr ⟨by decide,rfl⟩⟩
  have q := passed _ (List.mem_map_of_mem many)
  have e := Cancel.conv_substitute (Cancel.steps_conv q.steps) Guard.down
  rw [Guard.close_run] at e
  exact e

theorem recover_eq {r a : Row} (hp : Six r)
    (reads : ∀ σ, Passes σ (rows a) → Reads r σ)
    (complete : Complete (input r (checker a))) :
    ∃ σ, Passes σ (rows a) ∧ Conv (generic σ) r.term := by
  have hk : K ∈ input r (checker a) := .tail _ (.head _)
  obtain ⟨σ,trees,pass⟩ := first hp complete
  obtain ⟨v,l,timed,hd⟩ := six pass
  induction l using Nat.strongRecOn generalizing σ v with
  | ind l ih =>
    obtain ⟨m,t,W,cost,mem,args,eq,tail,lt⟩ := Last.first timed hd _ (start (tree trees)) rfl
    rcases List.mem_cons.mp mem with idU | other
    case inr =>
      have idK := List.mem_singleton.mp other
      unfold K at idK
      cases idK
      exact (TriadHead.lost (W none) tail.path hd).elim
    cases idU
    rw [run,Pair.combine] at tail eq
    rcases PairTrace.split_six (hp _) tail hd with good | ⟨v',l',path,head,le⟩
    · exact ⟨σ,pass,restore_eq (reads _ pass) (eq.trans good)⟩
    let U := rightArgs (W e) (W g)
    have built := saved args
    rw [checker, RankPack.packed] at path
    let τ := fun i => sub Last.shut (fields U i)
    let σ' := fun i => τ (Guard.old i)
    have p := path.subst (liftSub (Last.shut (d := 2)))
    rw [Last.close_body] at p
    have fresh : Spine (n := 1) none (liftSub (Last.shut (d := 2)) none) 0 := .base
    have shape := head.substitute (σ := liftSub (Last.shut (d := 2))) fresh
    have passed := Amplify.extract τ (rows a) p.path shape
    have ok : Passes σ' (rows a) := fun t h => Cancel.steps_conv (passed t h).steps
    obtain ⟨ρ,e⟩ := Amplify.outer τ leading (rest a)
    obtain ⟨w,m',q,newHead⟩ := six ok
    change Timed (Guard.test τ (Guard.layer (Amplify.seven (leading :: rest a)))) _ _ at p
    rw [e,instance_eq] at p
    have bound := Timed.bound p shape (q.subst (probe σ'))
    have closed : ∀ i, Built (input r (checker a)) (σ' i) :=
      fun _ => Last.closed hk (RankPack.tree built _)
    exact ih m' (Nat.lt_of_le_of_lt bound (Nat.lt_of_le_of_lt le lt)) σ' closed ok w q newHead

theorem recover {r a : Row} (hp : Six r)
    (reads : ∀ σ, Passes σ (rows a) → Reads r σ)
    (complete : Complete (input r (checker a))) :
    ∃ σ, Passes σ (rows a) ∧ Acts r σ := by
  obtain ⟨σ,p,q⟩ := recover_eq hp reads complete
  exact ⟨σ,p,realize q⟩

end FrontierResearch.PackedForce

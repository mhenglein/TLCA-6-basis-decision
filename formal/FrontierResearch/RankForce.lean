import FrontierResearch.RankPack

/-! Two local obligations handle both ordinary rules and a combined rule.
The short computation always starts from an actual tree on the input. -/
namespace FrontierResearch.RankForce
open T Parallel Head Consume Counts TriadHead RankRows
open Force (Passes delay)
open TriadRows (Env Row g)
open RankPack (fields input)

def Check (B : List Rule) (a : Row) :=
  ∃ W : V 2 → T 2, (∀ i, Tree B (W i)) ∧
    Conv (sub (liftSub W) (RankPack.body a).term) Cancel.target

def Split (B : List Rule) (a : Row) :=
  ∀ {m} (b : Body (m+1)), (⟨m+1,b⟩ : Rule) ∈ B →
    ∀ (W : V m → T 2), (∀ i, Tree B (W i)) →
    ∀ {t l}, Timed (sub (liftSub W) b.term) t l → Spine (n := 3) none t 6 →
      (∃ V' : V 2 → T 2, Conv (sub (liftSub W) b.term)
        (sub (liftSub V') RankMachine.body.term)) ∨
      (∃ U : V 2 → T 2, ∃ v r, (∀ i, Tree B (U i)) ∧
        Timed (sub (liftSub U) (RankPack.body a).term) v r ∧
        Spine (n := 3) none v 6 ∧ r ≤ l)

theorem first (a : Row) (complete : Complete (input a)) : Check (input a) a := by
  have kind : ∀ {m} (d : Body (m+1)), (⟨m+1,d⟩ : Rule) ∈ input a →
      Omits d ∨ Heads d ∨ (⟨m+1,d⟩ : Rule) = RankPack.J a := by
    intro m d mem
    rcases List.mem_cons.mp mem with hj | rest
    · exact .inr (.inr hj)
    rcases List.mem_cons.mp rest with hk | last
    · unfold K at hk
      cases hk
      exact .inl True.intro
    have hr := List.mem_singleton.mp last
    unfold RankMachine.R at hr
    cases hr
    exact .inr (.inl rfl)
  obtain ⟨W,trees,h⟩ := distinguished (b := RankPack.body a) complete kind
  rw [Guard.give_lift] at h
  exact ⟨W,trees,h⟩

theorem classify (a : Row) : Split (input a) a := by
  intro m d mem W trees t l path hd
  rcases List.mem_cons.mp mem with hj | rest
  · unfold RankPack.J at hj
    cases hj
    exact .inr ⟨W,_,_,trees,path,hd,Nat.le_refl _⟩
  rcases List.mem_cons.mp rest with hk | last
  · unfold K at hk
    cases hk
    exact (lost (W none) path.path hd).elim
  have hr := List.mem_singleton.mp last
  unfold RankMachine.R at hr
  cases hr
  exact .inl ⟨W,.refl _⟩

theorem assignment {B : List Rule} {a : Row} (hk : K ∈ B) (h : Check B a) :
    Guard.Solves B (rows a) := by
  obtain ⟨W,trees,eq⟩ := h
  rw [RankPack.body, RankPack.packed, ← Guard.give_lift] at eq
  let U := fields W
  let as := Amplify.seven (rows a)
  change Conv (Guard.run U (Guard.layer as)) _ at eq
  rw [Guard.layer_run] at eq
  have passed := Cancel.extract eq
  refine ⟨fun i => sub Guard.shut (U (Guard.old i)),
    fun _ => Guard.close_tree hk (RankPack.tree trees _), ?_⟩
  intro v mem
  have many : v ∈ as := List.mem_flatMap.mpr ⟨v,mem,List.mem_replicate.mpr ⟨by decide,rfl⟩⟩
  have q := passed _ (List.mem_map_of_mem many)
  have e := Cancel.conv_substitute (Cancel.steps_conv q.steps) Guard.down
  rw [Guard.close_run] at e
  exact e

theorem recover {B : List Rule} {a : Row} (hk : K ∈ B) (h : Check B a) (split : Split B a) :
    ∃ σ : Env, Passes σ (rows a) ∧ Act RankMachine.body (wk (σ g)) := by
  have timing {σ : Env} (pass : Passes σ (rows a)) :
      ∃ t l, Timed (generic 2 (σ g)) t l ∧ Spine (n := 3) none t 6 := by
    obtain ⟨e,erase,eq⟩ := (checks a σ pass).2
    exact six erase (eq ▸ pass leading (.head _))
  obtain ⟨σ,trees,pass⟩ := assignment hk h
  obtain ⟨v,l,timed,hd⟩ := timing pass
  induction l using Nat.strongRecOn generalizing σ v with
  | ind l ih =>
    have tree : Tree B (earlier 2 (σ g)) :=
      call_tree (from_closed (trees g)) (fun i => .name i)
    obtain ⟨m,t,W,r,mem,args,eq,tail,lt⟩ := Last.first timed hd _ (start tree) rfl
    rcases split t mem W args tail hd with ⟨V',good⟩ | ⟨U,v',l',built,path,head,le⟩
    · exact ⟨σ,pass,restore (checks a _ pass).1 (eq.trans good)⟩
    rw [RankPack.body, RankPack.packed] at path
    let τ := fun i => sub Last.shut (fields U i)
    let σ' := fun i => τ (Guard.old i)
    have p := path.subst (liftSub (Last.shut (d := 2)))
    rw [Last.close_body] at p
    have fresh : Spine (n := 1) none (liftSub (Last.shut (d := 2)) none) 0 := .base
    have shape := head.substitute (σ := liftSub (Last.shut (d := 2))) fresh
    have passed := Amplify.extract τ (rows a) p.path shape
    have ok : Passes σ' (rows a) := fun t h => Cancel.steps_conv (passed t h).steps
    obtain ⟨ρ,e⟩ := Amplify.outer τ leading (rest a)
    obtain ⟨w,m',q,newHead⟩ := timing ok
    change Timed (Guard.test τ (Guard.layer (Amplify.seven (leading :: rest a)))) _ _ at p
    rw [e] at p
    obtain ⟨erase,_,firstTest⟩ := (checks a _ ok).2
    let δ : V 3 → T 1 := cons (delay erase 6) (fun _ => z ⬝ z)
    have ee : Guard.test σ' leading = sub δ (generic 2 (σ' g)) := by
      unfold δ
      rw [applied]
      exact firstTest
    change Timed (sub ρ (Guard.test σ' leading)) _ _ at p
    rw [ee] at p
    have bound := Timed.bound p shape (q.subst δ)
    have closed : ∀ i, Built B (σ' i) :=
      fun _ => Last.closed hk (RankPack.tree built _)
    exact ih m' (Nat.lt_of_le_of_lt bound (Nat.lt_of_le_of_lt le lt)) σ' closed ok w q newHead

end FrontierResearch.RankForce

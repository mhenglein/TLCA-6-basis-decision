import FrontierResearch.PairShield
import FrontierResearch.TriadRows

/-! Soundness for arbitrary trees over K and the combined rule. We use
composition to obtain a first assignment, then minimize the probe cost. -/
namespace FrontierResearch.PairProof
open T Parallel Head Consume Counts TriadHead
open TriadRows (Row Env g H leading rest rows run Readback)
open Force (Passes Erases delay)
open Cancel (steps_conv)

def input (u : Body 6) : List Rule := [⟨6,u⟩,K]

def guard (a : Row) := Guard.layer (Amplify.seven (rows a))

def Six (b : Body 5) :=
  ∀ {d} (σ : V 4 → T d), Spine (n := d+1) none (sub (liftSub σ) b.term) 6

def Joint (u : Body 6) (b j : Body 5) (slot : V 4 → V 5) :=
  ∀ {d} (σ : V 5 → T d), ∃ c : T (d+2),
    sub (liftSub σ) u.term = PairTrace.gate c
      (sub (liftSub (fun i => σ (slot i))) b.term)
      (sub (liftSub (fun i => σ (slot i))) j.term)

theorem first {a : Row} {u : Body 6} {b : Body 5} {slot : V 4 → V 5}
    (hp : Six b) (joint : Joint u b (guard a) slot) (complete : Complete (input u)) :
    Guard.Solves (input u) (rows a) := by
  have others : ∀ {m} (t : Body (m+1)), (⟨m+1,t⟩ : Rule) ∈ input u →
      Omits t ∨ Heads t ∨ (⟨m+1,t⟩ : Rule) = ⟨6,u⟩ := by
    intro m t mem
    rcases List.mem_cons.mp mem with idU | other
    · exact .inr (.inr idU)
    have idK := List.mem_singleton.mp other
    unfold K at idK
    cases idK
    exact .inl True.intro
  obtain ⟨W,tree,eq⟩ := distinguished (b := u) complete others
  obtain ⟨c,defn⟩ := joint W
  rw [Guard.give_lift,defn] at eq
  let V' := fun i => W (slot i)
  have ok := PairShield.force_right (hp V') eq
  rw [← Guard.give_lift] at ok
  let as := Amplify.seven (rows a)
  change Conv (Guard.run V' (Guard.layer as)) _ at ok
  rw [Guard.layer_run] at ok
  have passed := Cancel.extract ok
  have hk : K ∈ input u := .tail _ (.head _)
  refine ⟨fun i => sub Guard.shut (V' (Guard.old i)),
    fun i => Guard.close_tree hk (tree _), ?_⟩
  intro v mem
  have many : v ∈ as := List.mem_flatMap.mpr ⟨v,mem,List.mem_replicate.mpr ⟨by decide,rfl⟩⟩
  have q := passed _ (List.mem_map_of_mem many)
  have e := Cancel.conv_substitute (steps_conv q.steps) Guard.down
  rw [Guard.close_run] at e
  exact e

theorem recover {a : Row} {u : Body 6} {b : Body 5} {slot : V 4 → V 5}
    (hp : Six b) (read : Readback b) (joint : Joint u b (guard a) slot)
    (complete : Complete (input u)) :
    ∃ σ : Env, Erases (H σ) ∧ Act b (wk (σ g)) ∧ Conv (run σ a) z := by
  have tests := TriadRows.controls read a
  have timing {σ : Env} (pass : Passes σ (rows a)) :
      ∃ t l, Timed (generic 4 (σ g)) t l ∧ Spine (n := 5) none t 6 := by
    obtain ⟨e,erase,eq⟩ := (tests σ pass).2
    exact six erase (eq ▸ pass leading (.head _))
  obtain ⟨σ,trees,pass⟩ := first hp joint complete
  obtain ⟨v,l,timed,hd⟩ := timing pass
  induction l using Nat.strongRecOn generalizing σ v with
  | ind l ih =>
    have tree : Tree (input u) (earlier 4 (σ g)) :=
      call_tree (from_closed (trees g)) (fun i => .name i)
    obtain ⟨m,t,W,r,mem,args,eq,tail,lt⟩ := Last.first timed hd _ (start tree) rfl
    rcases List.mem_cons.mp mem with idU | other
    case inr =>
      have idK := List.mem_singleton.mp other
      unfold K at idK
      cases idK
      exact (lost (W none) tail.path hd).elim
    cases idU
    obtain ⟨c,defn⟩ := joint W
    rw [defn] at tail eq
    let V' := fun i => W (slot i)
    rcases PairTrace.split_six (hp V') tail hd with good | ⟨v',l',path,head,le⟩
    · exact ⟨σ,TriadRows.erase pass,restore (tests _ pass).1 (eq.trans good),
        pass _ (.tail _ (.tail _ (List.mem_append_right _ (.head _))))⟩
    let τ := fun i => sub Last.shut (V' i)
    let σ' := fun i => τ (Guard.old i)
    have p := path.subst (liftSub (Last.shut (d := 4)))
    rw [Last.close_body] at p
    have fresh : Spine (n := 1) none (liftSub (Last.shut (d := 4)) none) 0 := .base
    have shape := head.substitute (σ := liftSub (Last.shut (d := 4))) fresh
    have passed := Amplify.extract τ (rows a) p.path shape
    have ok : Passes σ' (rows a) := fun t h => steps_conv (passed t h).steps
    obtain ⟨ρ,e⟩ := Amplify.outer τ leading (rest a)
    obtain ⟨w,m',q,newHead⟩ := timing ok
    change Timed (Guard.test τ (Guard.layer (Amplify.seven (leading :: rest a)))) _ _ at p
    rw [e] at p
    obtain ⟨erase,_,firstTest⟩ := (tests _ ok).2
    let δ : V 5 → T 1 := cons (delay erase 6) (fun _ => z ⬝ z)
    have ee : Guard.test σ' leading = sub δ (generic 4 (σ' g)) := by
      unfold δ
      rw [applied]
      exact firstTest
    change Timed (sub ρ (Guard.test σ' leading)) _ _ at p
    rw [ee] at p
    have bound := Timed.bound p shape (q.subst δ)
    have hk : K ∈ input u := .tail _ (.head _)
    have closed : ∀ i, Built (input u) (σ' i) := fun i => Last.closed hk (args _)
    exact ih m' (Nat.lt_of_le_of_lt bound (Nat.lt_of_le_of_lt le lt)) σ' closed ok w q newHead

/-- A representation extends from leaves to every closed tree. -/
theorem transfer {A B : List Rule} (h : ∀ r ∈ A, Represents B r.term)
    (complete : Complete A) : Complete B := by
  have all {t} (p : Built A t) : Represents B t := by
    induction p with
    | atom mem => exact h _ mem
    | ap _ _ hf ha =>
      obtain ⟨f,bf,ef⟩ := hf
      obtain ⟨a,ba,ea⟩ := ha
      exact ⟨_,.ap bf ba,.ap ef ea⟩
  intro t
  obtain ⟨v,bv,ev⟩ := complete t
  obtain ⟨w,bw,ew⟩ := all bv
  exact ⟨w,bw,ew.trans ev⟩

end FrontierResearch.PairProof

import FrontierResearch.Last

/-! An open implementation of S on two parameters is sufficient. The
constructor is used inductively on application trees, including its own
output. We obtain beta-conversion under a binder at each step. -/
namespace FrontierResearch.RankOpen
open T Parallel Consume Cancel

def Makes (B : List Rule) :=
  ∀ {n} {f g : T n}, Tree B f → Tree B g →
    ∃ w, Tree B w ∧ Conv w (lam (wk f ⬝ var none ⬝ (wk g ⬝ var none)))

theorem closed (a : T 0) (n : Nat) :
    wk (sub (n := n) Empty.elim a) = sub Empty.elim a := by
  unfold wk
  erw [ren_sub]
  congr 1
  funext i
  exact Empty.elim i

theorem abstract_one (hk : K ∈ B) (h : Makes B) {t : T (n+1)} (tree : Tree B t) :
    ∃ u : T n, Tree B u ∧ Conv u (lam t) := by
  have ck : Tree B (k : T n) := .atom hk
  induction tree with
  | name i =>
    cases i with
    | none =>
      obtain ⟨u,b,e⟩ := h ck ck
      exact ⟨u,b,e.trans (.lam (k_two _ _))⟩
    | some i => exact ⟨_,.ap ck (.name i),k_one _⟩
  | @atom r mem =>
    have q := k_one (sub (n := n) Empty.elim r.term)
    rw [closed] at q
    exact ⟨_,.ap ck (.atom mem),q⟩
  | ap _ _ hf ha =>
    obtain ⟨f,bf,ef⟩ := hf
    obtain ⟨a,ba,ea⟩ := ha
    obtain ⟨w,bw,ew⟩ := h bf ba
    have lift {s : T n} {v : T (n+1)} (c : Conv s (lam v)) :
        Conv (wk s ⬝ var none) v := by
      have r := conv_substitute c (fun i : V n => var (n := n+1) (some i))
      erw [sub_renaming (n := n+1) s some,sub_renaming (n := n+1) (lam v) some] at r
      exact (Conv.ap r (.refl _)).trans (open_lam _)
    exact ⟨w,bw,ew.trans (.lam (.ap (lift ef) (lift ea)))⟩

theorem enough (hk : K ∈ B) (h : Makes B) : Complete B := by
  have tree : Tree B S.body.term :=
    .ap (.ap (.name _) (.name _)) (.ap (.name _) (.name _))
  obtain ⟨_,b,e⟩ := abstract_one hk h tree
  obtain ⟨_,b',e'⟩ := abstract_one hk h b
  obtain ⟨_,b'',e''⟩ := abstract_one hk h b'
  have ready : Built B _ := Last.closed hk b''
  rw [show (Last.shut : V 0 → T 0) = (fun i => var (id i)) by
    funext i; exact Empty.elim i,sub_renaming,ren_id] at ready
  exact (criterion B).mpr ⟨⟨_,ready,e''.trans (.lam (e'.trans (.lam e)))⟩,
    ⟨_,.atom hk,.refl _⟩⟩

end FrontierResearch.RankOpen

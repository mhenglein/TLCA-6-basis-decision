import FrontierResearch.SingleLinked1215Full

/-! Integer ranks above a chosen set of leaves. The transfer uses no
assumption on those leaves. Soundness below uses the two inert names. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}

variable {d f : Int} {A : Raw → Int → Prop}

inductive Frame (A : Raw → Int → Prop) : Raw → Int → Prop
  | atom {p : Raw} {d : Int} : A p d → Frame A p d
  | k {p : Raw} {d : Int} : Frame A p d → Frame A (.k ⋄ p) (d+1)
  | u {p : Raw} {d : Int} : Frame A p d → Frame A (.u ⋄ p) (d+1)
  | app {p x : Raw} {d : Int} : Frame A p (d+1) → Frame A x (d+1) → Frame A (p ⋄ x) d
  | pre {p q : Raw} {d : Int} : Step rule p q → Frame A q d → Frame A p d
  | up {p : Raw} {d f : Int} : Frame A p d → d ≤ f → Frame A p f

theorem reduceRank (h : Frame A x d) : Frame A (R x) (d-1) := by
  have u : Frame A (Q x) (d-1) := .app (.up h (by omega)) (.up h (by omega))
  exact .app (.up h (by omega)) (.up u (by omega))

/-- A pass at nonnegative gain increases a rank by at most one.
When the operator has its own activation it cannot increase a rank. -/
theorem transfer (no : ¬Full N) (cost : n+m≤N)
    (v : Pass rule p x e r n) (act : On rule x r m) (gain : r.length≤e.length)
    (g : Frame A x d) :
    Frame A (p ⋄ x) (d+1) ∧ (¬Live rule p ∨ Frame A (p ⋄ x) d) := by
  induction n using Nat.strongRecOn generalizing p x e r m d with
  | ind n ih =>
    cases casesPass v with
    | step s w =>
      obtain ⟨v',b⟩ := ih _ (by omega) (by omega) w act gain g
      exact ⟨.pre (.left s) v',b.imp (no_move s) (.pre (.left s))⟩
    | k => exact ⟨.k g,.inl noK⟩
    | u => exact ⟨.u g,.inl noU⟩
    | one =>
      apply False.elim
      simp only [List.length_cons] at gain
      omega
    | @inner a b _ _ _ _ i j w h =>
      have hb := (fullBound no (by omega) w (.right h act)).1
      have ha := (fullBound no (by omega) h act).1
      rw [List.length_cons] at hb
      obtain ⟨a₁,a₀⟩ := ih _ (by omega) (by omega) h act (by omega) g
      have recv : ∀ {k : Int}, Frame A (a ⋄ x) k →
          Frame A (b ⋄ (a ⋄ x)) (k+1) ∧
            (¬Live rule b ∨ Frame A (b ⋄ (a ⋄ x)) k) :=
        fun u => ih _ (by omega) (by omega) w (.right h act)
          (by simp only [List.length_cons];omega) u
      obtain ⟨b₂,b₁⟩ := recv a₁
      have link : ∀ {k : Int}, d≤k → Frame A (b ⋄ (a ⋄ x)) (k+1) →
          Frame A (.u ⋄ a ⋄ b ⋄ x) k :=
        fun hk f => .pre fire (.app f (.up (reduceRank g) (by omega)))
      refine ⟨link (by omega) b₂,?_⟩
      rcases a₀ with h|f
      · rcases b₁ with hb|f
        · exact .inl (no_ap (no_ap noU h) hb)
        exact .inr (link (by omega) f)
      exact .inr (link (by omega) (recv f).1)
    | endBlock f w =>
      have u : FullIH N := fun v => fullBound no (Nat.le_of_lt v)
      have l := fullWalk no u w act (by omega)
      have y := (ih _ (by omega) (by omega) f (along w act) (by omega) (reduceRank g)).1
      exact ⟨.pre fire (.up y (by omega)),.inr (.pre fire (.up y (by omega)))⟩

def Inert (p : Raw) (d : Int) := (p = X ∧ 0 ≤ d) ∨ p = F
abbrev Rank := Frame Inert

theorem plainX : Rank X 0 := .atom (.inl ⟨rfl,Int.le_refl _⟩)
theorem plainF : Rank F d := .atom (.inr rfl)


theorem see (u : Rank p d) :
    Inert p d ∨ (∃ v, p=.k ⋄ v ∧ Rank v (d-1)) ∨
    (∃ v, p=.u ⋄ v ∧ Rank v (d-1)) ∨
    (∃ v w, p=v ⋄ w ∧ Rank v (d+1) ∧ Rank w (d+1)) ∨
    ∃ q, Step rule p q ∧ Rank q d := by
  induction u with
  | atom h => exact .inl h
  | k h => exact .inr (.inl ⟨_,rfl,.up h (by omega)⟩)
  | u h => exact .inr (.inr (.inl ⟨_,rfl,.up h (by omega)⟩))
  | app l r => exact .inr (.inr (.inr (.inl ⟨_,_,rfl,l,r⟩)))
  | pre s h => exact .inr (.inr (.inr (.inr ⟨_,s,h⟩)))
  | up _ le ih =>
    rcases ih with h|⟨_,e,r⟩|⟨_,e,r⟩|⟨_,_,e,g,r⟩|⟨_,s,h⟩
    · exact .inl (h.imp_left (fun ⟨a,l⟩ => ⟨a,Int.le_trans l le⟩))
    · exact .inr (.inl ⟨_,e,.up r (by omega)⟩)
    · exact .inr (.inr (.inl ⟨_,e,.up r (by omega)⟩))
    · exact .inr (.inr (.inr (.inl ⟨_,_,e,.up g (by omega),.up r (by omega)⟩)))
    exact .inr (.inr (.inr (.inr ⟨_,s,.up h le⟩)))

theorem primitive (h : Rank p d) : p ≠ .k ∧ p ≠ .u := by
  rcases see h with (⟨rfl,_⟩|rfl)|⟨_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,s,_⟩
  all_goals constructor <;> intro e <;> cases e
  all_goals cases s

theorem kBound (h : Rank (.k ⋄ a) d) : Rank a (d-1) := by
  rcases see h with (⟨g,_⟩|g)|⟨_,g,f⟩|⟨_,g,_⟩|⟨_,_,g,f,_⟩|⟨_,s,_⟩
  · cases g
  · cases g
  · cases g;exact f
  · cases g
  · cases g;exact ((primitive f).1 rfl).elim
  exact (stuckK s).elim

theorem uBound (h : Rank (.u ⋄ a) d) : Rank a (d-1) := by
  rcases see h with (⟨g,_⟩|g)|⟨_,g,_⟩|⟨_,g,f⟩|⟨_,_,g,f,_⟩|⟨_,s,_⟩
  · cases g
  · cases g
  · cases g
  · cases g;exact f
  · cases g;exact ((primitive f).2 rfl).elim
  exact (nu s).elim

theorem pairBound (h : Rank (.u ⋄ a ⋄ b) d) : Rank a d ∧ Rank b (d+1) := by
  rcases see h with (⟨g,_⟩|g)|⟨_,g,_⟩|⟨_,g,_⟩|⟨_,_,g,f,w⟩|⟨_,s,_⟩
  · cases g
  · cases g
  · cases g
  · cases g
  · cases g;exact ⟨.up (uBound f) (by omega),w⟩
  exact (stuckU s).elim

theorem preserveRank (s : Step rule p q) (h : Rank p d) : Rank q d := by
  induction s generalizing d with
  | k =>
    rcases see h with (⟨g,_⟩|g)|⟨_,g,_⟩|⟨_,g,_⟩|⟨_,_,g,f,_⟩|⟨_,v,j⟩
    · cases g
    · cases g
    · cases g
    · cases g
    · cases g;exact .up (kBound f) (by omega)
    cases SingleSuffix.unique v .k
    exact j
  | u =>
    rcases see h with (⟨g,_⟩|g)|⟨_,g,_⟩|⟨_,g,_⟩|⟨_,_,g,f,w⟩|⟨_,v,j⟩
    · cases g
    · cases g
    · cases g
    · cases g
    · cases g
      obtain ⟨l,r⟩ := pairBound f
      exact .app (.app r (.app (.up l (by omega)) (.up w (by omega))))
        (.up (reduceRank w) (by omega))
    cases SingleSuffix.unique v fire
    exact j
  | left u ih =>
    rcases see h with (⟨g,_⟩|g)|⟨_,g,_⟩|⟨_,g,_⟩|⟨_,_,g,f,w⟩|⟨_,v,j⟩
    · cases g
    · cases g
    · cases g;cases u
    · cases g;cases u
    · cases g;exact .app (ih f) w
    cases SingleSuffix.unique v (.left u)
    exact j

theorem neutralOnly {v : V 2} (s : Neutral v p i) (h : On rule p e n) :
    p=X ∧ e.length=0 := by
  induction s generalizing e n with
  | base => cases h with | hit a => exact ⟨rfl,a⟩
  | arg s ih =>
    rcases parts h with f|⟨_,_,_,_,g,_⟩
    · have l := (ih f).2
      cases l
    have aux : ∀ {p x e r i n}, Neutral v p i → Pass rule p x e r n → False := by
      intro p x e r i n q u
      induction q generalizing x e r n with
      | base => cases u with | step d => cases d
      | arg q ih =>
        cases u with
        | step d =>
          have stuck : ∀ {p q i}, Neutral v p i → Step rule p q → False := by
            intro p q i f g
            induction f generalizing q with
            | base => cases g
            | arg f ind =>
              cases g with
              | left l => exact ind l
              | k => cases f with | arg f => cases f
              | u => cases f with | arg f => cases f with | arg f => cases f
          exact stuck (.arg q) d
        | one => cases q
        | two => cases q with | arg f => cases f
    exact (aux s g).elim

theorem baseRank (h : Rank X d) : 0≤d := by
  rcases see h with (⟨_,l⟩|g)|⟨_,g,_⟩|⟨_,g,_⟩|⟨_,_,g,_⟩|⟨_,v,_⟩
  · exact l
  all_goals first | cases g | cases v

def Lower (n : Nat) := ∀ {p e d m}, m<n → Rank p d → On rule p e m → (e.length : Int) ≤ d

theorem singleU (no : ¬Full N) (le : n≤N) (ih : Lower n)
    (f : Rank (.u ⋄ a) d) (act : On rule (.u ⋄ a) e n) : (e.length : Int) ≤ d := by
  rcases parts act with h|⟨_,_,_,rfl,u,v⟩
  · cases h
  cases casesPass u with
  | step s => cases s
  | u g =>
    have l := (fullBound no (by omega) g (.left v)).1
    have j := ih (by omega) (uBound f) v
    simp only [List.length_cons] at l j ⊢
    omega

/-- The stack is entirely unrestricted. Only the origin of X and the
budget for earlier positive pairs matter. -/
theorem capacity (no : ¬Full N) (le : n≤N) (g : Rank p d)
    (act : On rule p e n) : (e.length : Int) ≤ d := by
  induction n using Nat.strongRecOn generalizing p e d with
  | ind n ih =>
    have aux : Lower n := fun lt => ih _ lt (by omega)
    rcases classify rule p with ⟨_,_,f⟩ | ⟨_,s⟩ | h
    · obtain ⟨rfl,u⟩ := neutralOnly f act
      have := baseRank g
      omega
    · obtain ⟨_,rfl,f⟩ := take s act
      exact aux (by omega) (preserveRank s g) f
    cases h with
    | k | u => cases act
    | k1 =>
      rcases parts act with h|⟨_,_,_,rfl,u,v⟩
      · cases h
      cases casesPass u with
      | step s => cases s
      | k =>
        have l := aux (by omega) (kBound g) v
        simp only [List.length_cons]
        omega
    | u1 => exact singleU no le aux g act
    | u2 =>
      obtain ⟨f,h⟩ := pairBound g
      rcases parts act with a|⟨_,_,_,rfl,u,v⟩
      · have j := singleU no le aux (.u f) a
        rw [List.length_cons] at j
        omega
      cases casesPass u with
      | step s => exact (nu s).elim
      | one =>
        have l := aux (by omega) h v
        simp only [List.length_cons] at l ⊢
        omega

theorem reserveRank (u : Fast t e s r i j m k) (f : Rank t d) :
    (e.length : Int)+1 ≤ d ∧ (r.length : Int)+2 ≤ d := by
  have h := capacity u.least (by omega) (reduceRank f) (.right u.outer (.right u.inner u.act))
  have := u.gain
  constructor <;> omega

theorem spare (u : Fast t e s r i j m k) : ¬Rank t ((r.length : Int)+1) :=
  fun f => by have := (reserveRank u f).2;omega

/-- The operator in a gain-one passage on an input at its rank
bound cannot itself activate a name on any stack. -/
theorem fullLoad (no : ¬ Full N) (cost : n+m≤N) (v : Pass rule p x e r n)
    (a : On rule x r m) (gain : r.length<e.length)
    (g : Rank x (r.length : Int)) : ¬ Live rule p := by
  rcases (transfer no cost v a (Nat.le_of_lt gain) g).2 with h|f
  · exact h
  have := capacity no cost f (.right v a)
  exact False.elim (by omega)

theorem noSplit (no : ¬ Full N) (le : i+j+m≤N)
    (u : Pass rule t (Q t) e s i) (v : Pass rule t t s r j)
    (a : On rule t r m) (h : Rank (Q t) d) : (e.length : Int) ≤ d := by
  by_cases g : s.length ≤ e.length
  · rcases (transfer no (by omega) u (.right v a) g h).2 with x|f
    · exact (x ⟨_,_,a⟩).elim
    exact capacity no (by omega) f (.right u (.right v a))
  have l := capacity no (by omega) h (.right v a)
  omega

theorem oneBarrier (no : ¬ Full N) (le : n≤N)
    (h : Pass rule p X e [] n) (l : Live rule p) : e=[] := by
  by_cases b : 0 < e.length
  · exact (fullLoad no (by omega) h (.hit rfl) b plainX l).elim
  exact List.length_eq_zero_iff.mp (by omega)

/-- Explicit equalities in the rank inequality. -/
theorem kSharp : Rank (.k ⋄ X) 1 ∧ On rule (.k ⋄ X) [F] 1 :=
  ⟨.k plainX,.right (.k (y:=F) (e:=[])) (.hit rfl)⟩

theorem uSharp : Rank (.u ⋄ (.k ⋄ X)) 2 ∧
    On rule (.u ⋄ (.k ⋄ X)) [.k,F] 3 := by
  refine ⟨.u (.k plainX),?_⟩
  have v : Pass rule .u (.k ⋄ X) [.k,F] [F] 2 :=
    .u (.left (.right .k (.left .here)))
  exact .right v (.right .k (.hit rfl))

theorem steppedNegative : Rank (R X) (-1) ∧ ¬ Live rule (R X) := by
  refine ⟨reduceRank plainX,?_⟩
  rintro ⟨_,_,g⟩
  have aux := neutralOnly (.arg .base) g
  cases aux.1

end FrontierResearch.SingleLinked1215

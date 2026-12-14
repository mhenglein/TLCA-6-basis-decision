import FrontierResearch.SingleSignalGap

/-! Allocate all seven state responses independently. -/
namespace FrontierResearch.SingleSignalProgram
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleMachine (Eqv arg pure)
open SingleOrbitBase (eval read step plug left strip applyK)
open SingleStaged (pad)
open SingleShadowSquare (square)
open SingleShape (Block dot)
local notation "K" => Raw.k
local notation "U" => Raw.u
open SingleBeaconBase

open SingleBeaconList
variable {r : Block} {p q x y z v w : Raw} {i j n m h s t : Nat} {xs : List Raw}
open SingleBeaconPlain
open SingleBeaconGate
open SingleBeaconFront (Hits)
variable {L : Raw} {req : List (Nat × Raw)}
open SingleSignalCode
open SingleBeaconSlot (slots Spaced Gap)
variable {f : Code}
open SingleSignalWeight

def point (h i : Nat) := width h - 3*i

def entry (s j : Nat) : Cmd → Raw
  | .give n u => val s j n (op u)
  | .use u => pad (s-j+4) (op u)

def put (h i : Nat) (f : Code) := (point h i,entry (width h) (point h i) (f i))

def codes (h : Nat) (f : Code) : Nat → List (Nat × Raw)
  | 0 => [put h 0 f]
  | i+1 => put h (i+1) f :: codes h f i

def request (h : Nat) (f : Code) :=
  SingleBeaconProgram.control h 29 1 :: SingleBeaconProgram.control h 42 4 ::
  SingleBeaconProgram.control h 53 5 ::
  (dist h+1,val (width h) (dist h+1) (width h-1) K) ::
  SingleBeaconProgram.control h (offset h-24) 2 ::
  SingleBeaconProgram.control h (offset h) 6 ::
  (width h-36,stop (width h) (width h-36)) ::
  SingleBeaconProgram.control h (width h-33) 3 :: codes h f 6

abbrev Loaded (r : Block) (h : Nat) (f : Code) (L : Raw) :=
  Layout r (J h) (B h) L (width h) (request h f)

theorem clean (s j : Nat) (c : Cmd) : pure (entry s j c) := by
  have g (b : Bool) : pure (op b) := by cases b <;> rfl
  cases c <;> exact padPure _ (g _)

theorem stages (h : Nat) (f : Code) (a : n ≤ 6) (b : Gap j (point h n)) :
    Spaced j (codes h f n) (width h) := by
  induction n generalizing j with
  | zero =>
    rw [codes,put,Spaced]
    exact ⟨b,clean _ _ _,by simp [Spaced,point]⟩
  | succ n ih =>
    rw [codes,put,Spaced]
    exact ⟨b,clean _ _ _,ih (by omega) (.inl (by unfold point width;omega))⟩

theorem space (g : Good h) (ne : h ≠ 4) (f : Code) : Spaced 3 (request h f) (width h) := by
  simp only [request,Spaced,SingleBeaconProgram.control]
  unfold Good at g
  exact ⟨.inr (.inr (by decide)),padPure _ rfl,.inr (.inr (by decide)),padPure _ rfl,
    .inr (.inr (by decide)),padPure _ rfl,(by unfold Gap dist;omega),padPure _ rfl,
    .inr (.inr (by unfold dist offset;omega)),padPure _ rfl,
    .inr (.inr (by unfold offset;omega)),padPure _ rfl,
    .inr (.inr (by unfold width offset;omega)),padPure _ rfl,
    .inl (by unfold width;omega),padPure _ rfl,
    stages _ _ (by decide) (.inr (.inr (by unfold point width;omega)))⟩

theorem existsL (r : Block) (g : Good h) (f : Code) : ∃ L, pure L ∧ Loaded r h f L := by
  by_cases e : h=4
  · subst h
    apply SingleSignalGap.repair r (cleanJ 4) (padPure _ rfl)
      (padPure _ rfl) (padPure _ rfl) (padPure _ rfl)
    simp only [Spaced,SingleBeaconProgram.control]
    exact ⟨.inr (.inl (by decide)),padPure _ rfl,
      .inr (.inr (by decide)),padPure _ rfl,.inr (.inr (by decide)),padPure _ rfl,
      .inr (.inr (by decide)),padPure _ rfl,.inl (by decide),padPure _ rfl,
      stages _ _ (by decide) (.inr (.inr (by decide)))⟩
  obtain ⟨L,c,a⟩ := slots r (cleanJ h) (B := B h) (padPure _ rfl) (space g e f)
  exact ⟨L,c,⟨a⟩⟩

theorem locate (a : i ≤ n) (h : Nat) (f : Code) : put h i f ∈ codes h f n := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact .head _
  | succ n ih =>
    by_cases e : i=n+1
    · subst i; exact .head _
    exact .tail _ (ih (by clear ih;omega))

theorem member (a : i ≤ 6) : put h i f ∈ request h f :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (locate a h f))))))))

theorem onJ (d : Loaded r h f L) (y : Raw) :
    E r (arm L y ⋄ J h) (pad (width h-1) K) := by
  have e : Hits r h (J h) (dist h+1) :=
    spend (selfJ r h) [eval r (J h),B h,J h,U ⋄ (K ⋄ B h) ⋄ J h]
      (by simp; unfold dist; omega)
  exact output d e (by unfold dist; omega) (by unfold dist width;omega)
    (.tail _ (.tail _ (.tail _ (.head _)))) y

theorem onState (d : Loaded r h f L) (y : Raw) (b : i ≤ 6) :
    Hits r h (state (arm L y) i) (width h-3*i) := by
  have g := onJ d y
  rw [show width h-1 = 3*i+(width h-3*i-1) by unfold width;omega] at g
  exact spend (SingleBeaconStageChain.layers i _ g)
    [eval r (J h),B h,J h,U ⋄ (K ⋄ B h) ⋄ state (arm L y) i]
    (by simp; unfold width;omega)

theorem install (d : Loaded r h f L) (y : Raw) : Coded r (arm L y) f := by
  intro i a
  have e := onState d y a
  have m := member (h := h) (f := f) a
  unfold put point at m
  cases c : f i with
  | give n b =>
    rw [c,entry] at m
    exact output d e (by unfold width;omega) (by omega) m y
  | use b =>
    rw [c,entry] at m
    apply (dispatch (p := op b) (n := 1) d e (by unfold width;omega) (by omega) m y).trans
    exact left (applyK _ _ _) _

end FrontierResearch.SingleSignalProgram

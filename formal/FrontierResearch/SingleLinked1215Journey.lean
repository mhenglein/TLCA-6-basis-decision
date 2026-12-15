import FrontierResearch.SingleLinked1215Exposure

/-! First-slot paths in the exceptional activation. -/
namespace FrontierResearch.SingleLinked1215
open SingleTrace SingleStack SingleExtract SingleFollow SingleFollowHead
open SingleTimeBase SingleRightForm SingleRightTrack

variable {t a b p q v w x y z : Raw} {e r s l : List Raw} {i j m n k N : Nat}
variable {B : Raw} {D : List Raw}


open SingleRightFilter (Guard)

/-- Follow maximal receivers until a given first slot. -/
inductive Journey (t q : Raw) (r : List Raw) : Raw → List Raw → Nat → Prop
  | done : Journey t q r q r 0
  | step {p v : Raw} {e : List Raw} {i : Nat} :
      Step rule p v → Journey t q r v e i → Journey t q r p e (i+1)
  | inner {a b : Raw} {e s : List Raw} {i j : Nat} :
      Pass rule b (a ⋄ t) (R t::e) s i → e.length=s.length →
      Journey t q r a s j → Journey t q r (.u ⋄ a ⋄ b) e (i+j+1)

theorem onward (v : Journey t q r p e n) (u : On rule (q ⋄ t) r m) :
    On rule (p ⋄ t) e (n+m) := by
  induction v with
  | done => rw [Nat.zero_add];exact u
  | step d _ ih => rw [Nat.add_right_comm];exact SingleFollow.push (.left d) ih
  | inner f _ _ ih =>
    rw [Nat.add_right_comm,Nat.add_assoc _ _ m]
    exact SingleFollow.push fire (.left (.right f ih))

theorem journeyStrip (no : ¬Earn N) (free : ¬Encounter N) (le : n≤N)
    (clear : ∀ {x}, Step rule (p ⋄ t) x → ¬Wall t x) (src : Source (p ⋄ t) e k)
    (v : Journey t q r p e n) (a : On rule (q ⋄ t) r m) :
    Fold (q ⋄ t) (p ⋄ t) e r n ∧ Strip t p q e r := by
  induction v generalizing k with
  | done => exact ⟨.here,.inl ⟨.here,rfl⟩⟩
  | @step _ _ e _ d _ ih =>
    have f : Fold _ (_ ⋄ t) e e 1 := .step (.left d) .here
    obtain ⟨b,h⟩ := ih (by omega) (fun d' bad => clear (.left d) (.step d' bad))
      (moveSource src f)
    exact ⟨.step (.left d) b,stripStep h d⟩
  | @inner c b l s i j u len path ih =>
    have act := onward path a
    have f : Fold (b ⋄ (c ⋄ t) ⋄ R t) (.u ⋄ c ⋄ b ⋄ t) l l 1 := .step fire .here
    have w : Wall t (R t) := .core (.feed .root)
    have v₀ := (peaks no free).1 (by omega) u act (by rw [List.length_cons,len])
    have cut := (press no free (by omega) v₀ act w).resolve_left (clear fire)
    have move := moveSource src f
    have price := pay no free (by omega) u act len w (clear fire) move
    obtain ⟨h,d⟩ := ih (by omega) (fun z bad => clear fire (foldWall cut (.step z bad)))
      (moveSource move cut)
    exact ⟨.step fire (.join cut h),stripInner d cut price⟩

inductive Exceptional (B : Raw) (D : List Raw) : Raw → List Raw → Nat → Prop
  | stop {p : Raw} {e : List Raw} {i : Nat} :
      Remainder B D p e i → Exceptional B D p e i
  | step {p q : Raw} {e : List Raw} {i : Nat} :
      Step rule p q → Exceptional B D q e i → Exceptional B D p e (i+1)
  | inner {a b z : Raw} {e s : List Raw} {i j : Nat} :
      Pass rule b (a ⋄ z) (R z::e) s i → e.length=s.length →
      Exceptional B D a (z::s) j → Exceptional B D (.u ⋄ a ⋄ b) (z::e) (i+j+1)

theorem separatePulse (h : Pulse B D p e n) : Tier p e n ∨ Exceptional B D p e n := by
  induction h with
  | regular v => exact .inl v
  | special v => exact .inr (.stop v)
  | step d _ ih =>
    rcases ih with ⟨_,_,_,_,cost,v,a⟩|u
    · exact .inl ⟨_,_,_,_,by omega,.step d v,a⟩
    exact .inr (.step d u)
  | inner f len _ ih =>
    rcases ih with ⟨_,_,_,_,cost,v,a⟩|u
    · exact .inl ⟨_,_,_,_,by omega,.pair f len.symm v,a⟩
    exact .inr (.inner f len u)

theorem finalPosition (u : Exceptional B D p (t::e) n) :
    ∃ q l i j, i+j=n ∧ Journey t q l p e i ∧ Remainder B D q (t::l) j := by
  generalize eq : t::e=s at u
  induction u generalizing e with
  | stop v =>
    subst_vars
    exact ⟨_,_,_,_,Nat.zero_add _,.done,v⟩
  | step d _ ih =>
    obtain ⟨_,_,_,_,b,k,v⟩ := ih eq
    exact ⟨_,_,_,_,by omega,.step d k,v⟩
  | inner f len _ ih =>
    cases eq
    obtain ⟨_,_,_,_,b,k,v⟩ := ih rfl
    exact ⟨_,_,_,_,by omega,.inner f len k,v⟩

def EndGuard (p : Raw) := (∃ y, Under (.k ⋄ y) p) ∨
  (∃ y, Under (.u ⋄ y) p ∧ Guard y)

theorem underPath (d : Path rule p q) : Under q p := by
  induction d with
  | done => exact .here
  | more h _ ih => exact .step h ih

theorem finalGuard (h : Exceptional B D p e i) : EndGuard p := by
  induction h with
  | stop u =>
    cases u with
    | bare _ _ b d =>
      obtain ⟨_,_,_,_,_,k,_⟩ := bandPeak b d
      exact .inr ⟨_,.here,peakGuard k⟩
    | one _ _ b d =>
      cases b with
      | add _ model g =>
        rcases modelHead model with h|h
        · exact .inl ⟨_,.inner (underPath h)⟩
        obtain ⟨_,_,_,_,_,k,_⟩ := bandPeak g d
        exact .inr ⟨_,.inner (underPath h),peakGuard k⟩
  | step s _ ih =>
    rcases ih with ⟨_,v⟩|⟨_,v,h⟩
    · exact .inl ⟨_,.step s v⟩
    exact .inr ⟨_,.step s v,h⟩
  | inner _ _ _ ih =>
    rcases ih with ⟨_,v⟩|⟨_,v,h⟩
    · exact .inl ⟨_,.inner v⟩
    exact .inr ⟨_,.inner v,h⟩

end FrontierResearch.SingleLinked1215

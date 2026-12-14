import FrontierResearch.SinglePrefix

/-! A rule headed by its first binder. At first the operands may be
second-headed trees, or trees using only t. The remaining operands may
mix t and x in any way. -/
namespace FrontierResearch.SingleFirstHead
open SingleTrace SingleHead SinglePrefix
open TriadRows (Row)
open LastBlock (basis)

def only : Row → Bool
  | .leaf (some (some none)) => true
  | .leaf _ => false
  | .fork a b => only a && only b

def noB : Row → Bool
  | .leaf (some none) => false
  | .leaf _ => true
  | .fork a b => noB a && noB b

def second : Row → Bool
  | .leaf (some none) => true
  | .leaf _ => false
  | .fork a _ => second a

def lead : Row → Bool
  | .leaf (some (some none)) => true
  | .leaf _ => false
  | .fork a b => lead a && (only b || second b)

def covers : Row → Bool
  | .leaf i => lead (.leaf i)
  | .fork a b => lead (.fork a b) || (covers a && noB b)

theorem first_later (h : covers d) (v : Later c a) : Later c (run a b z d) := by
  have aux {d} (t : lead d) : Later c (run a b z d) := by
    induction d with
    | leaf i => match i with
      | none | some none => contradiction
      | some (some none) => exact v
    | fork _ _ f _ => exact later_ap (f (Bool.and_eq_true_iff.mp t).1) _
  induction d with
  | leaf => exact aux h
  | fork p q f _ =>
    rcases Bool.or_eq_true_iff.mp h with t | t
    · exact aux t
    · exact later_ap (f (Bool.and_eq_true_iff.mp t).1) _

theorem second_later (h : second d) (v : Later c b) : Later c (run a b z d) := by
  induction d with
  | leaf i => match i with
    | none | some (some none) => contradiction
    | some none => exact v
  | fork _ _ f _ => exact later_ap (f h) _

theorem use_first (h : covers c) (v : Live c (.u ⋄ a)) : Live c a := by
  cases v with
  | ap _ a => exact a
  | quiet p n =>
    apply Live.quiet (parts p n).2.1
    intro e
    exact n (earlier (earlier ((later_step .u).mpr (first_later h e))))

theorem dynamic (h : noB d) (v : Live c a) (w : Live c z) : Live c (run a b z d) := by
  induction d with
  | leaf i => match i with
    | none => exact w
    | some none => contradiction
    | some (some none) => exact v
  | fork _ _ f g =>
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
    exact .ap (f s) (g t)

theorem live_run (d : Row) (u : Live c a) (v : Live c b) (w : Live c z) :
    Live c (run a b z d) := by
  induction d with
  | leaf i => match i with
    | none => exact w
    | some none => exact v
    | some (some none) => exact u
  | fork _ _ f g => exact .ap f g

theorem const_arg (h : only d) (ha : Plain c a) :
    Plain c (run a b z d) ∧ run a b z d = run a b X d := by
  induction d with
  | leaf i => match i with
    | none | some none => contradiction
    | some (some none) => exact ⟨ha,rfl⟩
  | fork _ _ f g =>
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨.ap (f s).1 (g t).1,by rw [run,run,(f s).2,(g t).2]⟩

theorem initial (h : lead d) (ha : Plain c a) (v : Later c b) :
    Plain c (run a b z d) ∧ Change (Later c) (run a b z d) (run a b X d) := by
  induction d with
  | leaf i => match i with
    | none | some none => contradiction
    | some (some none) => exact ⟨ha,.same⟩
  | fork p q f _ =>
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨m,n⟩ := f s
    rcases Bool.or_eq_true_iff.mp t with e | e
    · obtain ⟨p,r⟩ := const_arg (z := z) (b := b) e ha
      exact ⟨.ap m p,.ap n (r ▸ .same)⟩
    · exact ⟨.ap m (.known (second_later e v)),.ap n (.win (second_later e v))⟩

theorem main (h : covers d) (ha : Plain c a) (v : Later c b)
    (a' : Live c a) (z' : Live c z) (n : ¬ Later c (run a b X d)) : Live c (run a b z d) := by
  have start {p} (t : lead p) (n : ¬ Later c (run a b X p)) : Live c (run a b z p) := by
    obtain ⟨r,e⟩ := initial (z := z) t ha v
    exact .quiet r (fun g => n (replace g e))
  induction d with
  | leaf => exact start h n
  | fork p q f _ =>
    rcases Bool.or_eq_true_iff.mp h with e | e
    · exact start e n
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp e
    exact .ap (f s (fun g => n (later_ap g _))) (dynamic t a' z')

theorem blocked (h : covers c) : ¬ Complete (basis c) := by
  apply SinglePrefix.fails
  intro a b z v w no
  cases v with
  | ap p q => exact no (live_run c (use_first h p) q w)
  | quiet p n =>
    obtain ⟨pa,pb,na⟩ := parts p n
    have va := use_first h (.quiet pa na)
    apply no (live_run c va (.quiet pb ?_) w)
    intro e
    exact no (main h (parts pa na).2.1 e va w (fun t => n (earlier ((later_step .u).mpr t))))

end FrontierResearch.SingleFirstHead

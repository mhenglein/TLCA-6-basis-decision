import FrontierResearch.SingleUnitLetters

/-! The word has odd length. Removing pairs interchanges two concrete terms at the receiver, without extensionality. -/
namespace FrontierResearch.SingleUnitSwitch
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleWordStock (U)
open SingleWordList (emit sizeE read)
open SingleBlankBase (rank)
open SingleSoleBase (P)
open SingleSoleFire (fire)
open SingleSpot (Last)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleUnitBase (Case basic countP)
open SingleUnitFlow (Valid)
open SingleUnitFrame (Frame)
variable {b : Frame s}
open SingleUnitTable (q B recvr start)
open SingleUnitLayout (Layout)
variable {d : Layout b}
open SingleUnitFlow (only valid)
open SingleUnitStart (Initial)
open SingleUnitLetters (Atom)

def v0 (s : Spec) := SingleUnitTable.V s
def letters (s : Spec) := emit (v0 s) [B s] s.w
def last (s : Spec) := if rank s=1 then B s else v0 s
def other (d : Layout b) (x : T 1) := Initial d x ⬝ last s
def G (s : Spec) (p : T 1) := U s ⬝ p ⬝ v0 s

theorem endAt (s : Spec) : Atom s (last s) := by
  unfold last;split
  · exact .inl rfl
  exact .inr rfl

theorem size (s : Spec) : (letters s).length=P s := by
  rw [letters,sizeE,List.length_cons,List.length_nil,Nat.mul_one];rfl

theorem send (c : Case s) (x : T 1) :
    Conv (spell (v0 s) x s.w) (app x (letters s)) :=
  read (basic c (B s)) x s.w

theorem allowed (s : Spec) (w : Word) : Valid (Atom s) (emit (v0 s) [B s] w) := by
  induction w with
  | start => exact only (.inl rfl)
  | L _ ih => exact valid ih (only (.inl rfl))
  | D _ ih => exact valid ih (only (.inr rfl))

theorem ends (c : Case s) : Last (letters s) (last s) := by
  rcases c.d.ending with ⟨w,e⟩|⟨w,e⟩
  · rw [letters,last,rank,e,emit];exact ⟨_,rfl⟩
  rw [letters,last,rank,e,emit];exact ⟨_,rfl⟩

theorem even {l : Terms} (d : Layout b) (x : T 1) (h : Valid (Atom s) l) (e : l.length%2=0) :
    Conv (app (Initial d x) l) (Initial d x) := by
  match l with
  | [] => exact .refl _
  | [_] => contradiction
  | a::v::l =>
    have p := h a (.head _)
    have q := h v (.tail _ (.head _))
    have g : Valid (Atom s) l := fun y j => h y (.tail _ (.tail _ j))
    rw [List.length_cons,List.length_cons] at e
    exact (lift (SingleUnitLetters.pair d x p q) l).trans (even d x g (by omega))

theorem receive (c : Case s) (x : T 1) :
    Conv (recvr s ⬝ x) (G s (app x (letters s))) :=
  (fire c.d (v0 s) (U s) x).trans (.ap (.ap (.refl _) (send c x)) (.refl _))

theorem toLong (d : Layout b) (x : T 1) :
    Conv (recvr s ⬝ Initial d x) (G s (other d x)) := by
  have h : Valid (Atom s) (letters s) := allowed s _
  have e := size s
  obtain ⟨t,u⟩ := ends b.c
  have q := receive b.c (Initial d x)
  rw [u,List.length_append,List.length_cons,List.length_nil,countP b.c] at e
  rw [u] at h
  rw [u,append] at q
  have k := even d x (l := t) (fun y i => h y (List.mem_append_left _ i)) (by omega)
  exact q.trans (.ap (.ap (.refl _) (.ap k (.refl _))) (.refl _))

theorem toShort (d : Layout b) (x : T 1) :
    Conv (recvr s ⬝ other d x) (G s (Initial d x)) := by
  have e : (last s::letters s).length%2=0 := by
    rw [List.length_cons,size,countP b.c];omega
  have h := even d x (valid (only (endAt s)) (allowed s s.w)) e
  exact (receive b.c (other d x)).trans (.ap (.ap (.refl _) h) (.refl _))

end FrontierResearch.SingleUnitSwitch

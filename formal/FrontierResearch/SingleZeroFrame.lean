import FrontierResearch.SingleZeroReceive

/-! Positions in the initial programmed list and in the control response. Only the two-copy LD startup can require a special entry. -/
namespace FrontierResearch.SingleZeroFrame
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleBlankBase (Layers Data eval rank)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleOneTail (base)
variable {v : Layers}
open SingleZeroSelector (bound)
open SingleZeroPrescribe (Fill)

def Mode (s : Spec) (n : Nat) :=
  n=0 ∨ (R s=2 ∧ rank s=2 ∧ 2 ≤ n)

structure Size (s : Spec) where
  d : Data s
  n : Nat
  mode : Mode s n
  a : Nat
  high : bound s d.v+2*R s+10+n ≤ a
  h : Nat
  room : a+5 ≤ h
  can : Fill s (a+5) h

structure Frame (s : Spec) extends Size s where
  N : Nat
  u : Nat
  mark : h ≤ u
  space : u+2 ≤ N
  layers : Option Layers

def W0 (b : Frame s) := J s*b.N+D s
def H (b : Frame s) := W0 b+b.N+R s
def I (b : Frame s) := b.a+1-R s
def pos (b : Frame s) := b.a+1-b.n
def index (b : Frame s) := W0 b+b.u

def payload (b : Frame s) (x : T 1) : T 1 :=
  match b.layers with
  | none => base s b.d.a x
  | some v => eval s (base s b.d.a x) v

theorem sizeOfMode (d : Data s) (m : Mode s n) :
    ∃ b : Size s, b.d=d ∧ b.n=n := by
  let a := bound s d.v+2*R s+10+n
  obtain ⟨h,e,c⟩ := SingleZeroPrescribe.fill d (a+5)
  exact ⟨⟨d,n,m,a,Nat.le_refl _,h,e,c⟩,rfl,rfl⟩

theorem big (b : Frame s) : b.N ≤ W0 b := by
  have h := Nat.le_mul_of_pos_left b.N (show 0<J s from positive _)
  unfold W0
  omega

theorem wide (b : Frame s) : b.a+7 ≤ b.N ∧ b.N+2 ≤ H b ∧ b.a+5 ≤ b.h := by
  have := b.room
  have := b.space
  have := b.mark
  have := b.d.r
  unfold H
  exact ⟨by omega,by omega,by omega⟩

theorem late (b : Frame s) : b.h ≤ index b ∧ index b+4 ≤ H b := by
  have := b.space
  have := b.mark
  have := b.d.r
  unfold H index
  exact ⟨by omega,by omega⟩

end FrontierResearch.SingleZeroFrame

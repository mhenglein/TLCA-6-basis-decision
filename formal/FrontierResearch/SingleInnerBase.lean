import FrontierResearch.SingleThreshold
import FrontierResearch.SingleList
import FrontierResearch.SingleInside

/-! A raw inner list, its padded call, and the exact cost of selecting one of its blocks. -/
namespace FrontierResearch.SingleInnerBase
open T SingleWire SingleLength SingleList
open SingleShape (Block dot)
open SingleRetract (eval)
open SingleSeries (pad old_pad)
open SingleGrade (extra push)
variable {l f g : List Block} {q : Block} {x y a b : T 1} {i j : Nat}
open LastBlock (feed)
open SingleShape (feed_append)
open TriadRows (Row gr kr hole)

def form (l : List Block) : SingleTail.Form := ⟨true,[],l,dot,[]⟩
abbrev rule (l : List Block) := SingleTail.row (form l)
abbrev U (l : List Block) := SingleGrade.U (form l)
abbrev w (l : List Block) (a : T 1) := U l ⬝ pad l.length a
abbrev W (l : List Block) (a b : T 1) := w l a ⬝ b
abbrev Known (l : List Block) := SingleGrade.Known (form l)
def slots (l : List Block) (x : T 1) := l.map (eval x)
def inner (l : List Block) (a x : T 1) := app a (slots l x) ⬝ x

theorem shape (l : List Block) :
    rule l = .fork (.fork gr (.fork (feed kr l) hole)) hole := by
  unfold rule SingleTail.row SingleShape.nest form
  rw [feed_append]
  rfl

theorem read (s : V 3 → T 1) (a : Row) (l : List Block) :
    sub s (feed a l).term = app (sub s a.term) (slots l (s none)) := by
  induction l generalizing a with
  | nil => rfl
  | cons q l ih =>
    rw [feed,ih,Body.term,sub,SingleTail.read]
    rfl

theorem raw (l : List Block) (a b x : T 1) :
    Conv (U l ⬝ a ⬝ b ⬝ x) (b ⬝ inner l a x ⬝ x) := by
  let s : V 3 → T 1 := cons x (cons b (cons a Empty.elim))
  have r : Conv (U l ⬝ a ⬝ b ⬝ x) (sub s (rule l).term) :=
    (push (RankPack.two (rule l).term a b) x).trans
      (Conv.beta (rule l).term x (cons b (cons a Empty.elim)))
  apply r.trans
  rw [shape,Body.term,sub,Body.term,sub,Body.term,sub,read]
  exact .refl _

theorem fire (l : List Block) (a b x : T 1) :
    Conv (W l a b ⬝ x) (b ⬝ (a ⬝ x) ⬝ x) :=
  zero (SingleTail.run (form l) a b x)

theorem oldw (h : Known l a) : Known l (w l a) :=
  old_ap (old_u _) (old_pad _ h)

theorem known (h : Known l a) (v : Known l b) : Known l (W l a b) :=
  old_ap (oldw h) v

theorem sizeSlots (l : List Block) (x : T 1) : (slots l x).length=l.length :=
  List.length_map _

theorem appendSlots (f g : List Block) (x : T 1) :
    slots (f++g) x = slots f x ++ slots g x := List.map_append

def box (l : List Block) (a y : T 1) := W l a (U l ⬝ y)

theorem openBox (l : List Block) (a y z : T 1) :
    Conv (box l a y ⬝ z) (a ⬝ z ⬝ inner l y z ⬝ z) :=
  (fire _ _ _ _).trans (raw _ _ _ _)

def gate (l : List Block) (i : Nat) := U l ⬝ pad i k ⬝ k

theorem oldGate (l : List Block) (i : Nat) : Known l (gate l i) :=
  old_ap (old_ap (old_u _) (old_pad _ (old_k _))) (old_k _)

theorem select (f g : List Block) (q : Block) (x : T 1) :
    Added (eval x q) g.length (gate (f++q::g) f.length ⬝ x) := by
  apply before _ ((raw _ _ _ _).trans (k_two _ _))
  unfold inner
  rw [appendSlots,SingleList.append]
  have j := lift (erase k (slots f x) (sizeSlots _ _)) (slots (q::g) x)
  apply before _ (push j x)
  change Added _ _ (app (k ⬝ eval x q) (slots g x) ⬝ x)
  have u := extra (count (k ⬝ eval x q) (slots g x)) x
  rw [sizeSlots] at u
  obtain ⟨z,v⟩ := strip u
  exact SingleTail.shift (k_two _ _) v

end FrontierResearch.SingleInnerBase

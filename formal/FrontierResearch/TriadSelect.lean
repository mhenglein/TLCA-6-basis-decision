import FrontierResearch.Tests

/-! Selector equations for the proposed three-rule construction.

The file is deliberately small and keeps the selector as an ordinary
application tree.  It is an exploratory component of the next reduction,
not part of the released thirteen-rule proof. -/
namespace FrontierResearch.TriadSelect
open FrontierResearch
open T Force

def selector (k : T 1) : Nat → T 1
  | 0 => k
  | n+1 => k ⬝ selector k n

def a2 {n} (x y : Body n) : Body n := .fork x y
def a3 {n} (x y z : Body n) : Body n := a2 (a2 x y) z
def a4 {n} (x y z u : Body n) : Body n := a2 (a3 x y z) u
def a5 {n} (x y z u v : Body n) : Body n := a2 (a4 x y z u) v
def a6 {n} (x y z u v w : Body n) : Body n := a2 (a5 x y z u v) w

abbrev t : Body 5 := .leaf (some (some (some (some none))))
abbrev v : Body 5 := .leaf (some (some (some none)))
abbrev w : Body 5 := .leaf (some (some none))
abbrev x : Body 5 := .leaf (some none)
abbrev h : Body 5 := .leaf none

def body : Body 5 :=
  let p :=
    let b1 := a2 t (a2 t (a2 t (a2 w x)))
    let e2 := a2 t t
    let b2 := a2 e2 (a2 e2 (a3 v w x))
    let e3 := a3 t t t
    let b3 := a2 e3 w
    a2 (a5 t b1 b2 b3
      (a3 (a3 v x h) (a3 w x h) h)) t
  let b1 := a2 h (a2 h (a2 h (a2 h p)))
  let e2 := a2 h h
  let b2 := a2 e2 (a2 e2 (a2 e2 t))
  let e3 := a3 h h h
  let b3 := a2 e3 (a2 e3 v)
  let e4 := a4 h h h h
  let b4 := a2 e4 w
  a2 (a6 h b1 b2 b3 b4 x) h

def output (t v w x h : T 1) : T 1 :=
  sub (cons h (cons x (cons w (cons v (cons t Empty.elim))))) body.term

def pTerm (t v w x h : T 1) : T 1 :=
  let b1 := t ⬝ (t ⬝ (t ⬝ (w ⬝ x)))
  let e2 := t ⬝ t
  let b2 := e2 ⬝ (e2 ⬝ (v ⬝ w ⬝ x))
  let e3 := t ⬝ t ⬝ t
  let b3 := e3 ⬝ w
  (t ⬝ b1 ⬝ b2 ⬝ b3 ⬝ ((v ⬝ x ⬝ h) ⬝ (w ⬝ x ⬝ h) ⬝ h)) ⬝ t

def outTerm (t v w x h : T 1) : T 1 :=
  let b1 := h ⬝ (h ⬝ (h ⬝ (h ⬝ pTerm t v w x h)))
  let e2 := h ⬝ h
  let b2 := e2 ⬝ (e2 ⬝ (e2 ⬝ t))
  let e3 := h ⬝ h ⬝ h
  let b3 := e3 ⬝ (e3 ⬝ v)
  let e4 := h ⬝ h ⬝ h ⬝ h
  let b4 := e4 ⬝ w
  (h ⬝ b1 ⬝ b2 ⬝ b3 ⬝ b4 ⬝ x) ⬝ h

/-! The two choice trees are factored only for the conversion proofs below.
Their definitions are still ordinary application trees. -/
def c4 (s a b c d : T 1) : T 1 :=
  let e2 := s ⬝ s
  let e3 := s ⬝ s ⬝ s
  let b1 := s ⬝ (s ⬝ (s ⬝ a))
  let b2 := e2 ⬝ (e2 ⬝ b)
  let b3 := e3 ⬝ c
  (s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ d) ⬝ s

def c5 (s a b c d e : T 1) : T 1 :=
  let b1 := s ⬝ (s ⬝ (s ⬝ (s ⬝ a)))
  let e2 := s ⬝ s
  let b2 := e2 ⬝ (e2 ⬝ (e2 ⬝ b))
  let e3 := s ⬝ s ⬝ s
  let b3 := e3 ⬝ (e3 ⬝ c)
  let e4 := s ⬝ s ⬝ s ⬝ s
  let b4 := e4 ⬝ d
  (s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ b4 ⬝ e) ⬝ s

theorem c4_eq_pTerm (t v w x h : T 1) :
    c4 t (w ⬝ x) (v ⬝ w ⬝ x) w ((v ⬝ x ⬝ h) ⬝ (w ⬝ x ⬝ h) ⬝ h) =
      pTerm t v w x h := by
  rfl

theorem c5_eq_outTerm (t v w x h : T 1) :
    c5 h (pTerm t v w x h) t v w x = outTerm t v w x h := by
  rfl

theorem app1 {a b : T 1} (p : Conv a b) (c : T 1) :
    Conv (a ⬝ c) (b ⬝ c) :=
  .ap p (.refl _)

theorem app2 {a b : T 1} (p : Conv a b) (c d : T 1) :
    Conv (a ⬝ c ⬝ d) (b ⬝ c ⬝ d) :=
  .ap (.ap p (.refl _)) (.refl _)

theorem app3 {a b : T 1} (p : Conv a b) (c d e : T 1) :
    Conv (a ⬝ c ⬝ d ⬝ e) (b ⬝ c ⬝ d ⬝ e) :=
  .ap (.ap (.ap p (.refl _)) (.refl _)) (.refl _)

theorem app4 {a b : T 1} (p : Conv a b) (c d e f : T 1) :
    Conv (a ⬝ c ⬝ d ⬝ e ⬝ f) (b ⬝ c ⬝ d ⬝ e ⬝ f) :=
  .ap (.ap (.ap (.ap p (.refl _)) (.refl _)) (.refl _)) (.refl _)

theorem app5 {a b : T 1} (p : Conv a b) (c d e f g : T 1) :
    Conv (a ⬝ c ⬝ d ⬝ e ⬝ f ⬝ g) (b ⬝ c ⬝ d ⬝ e ⬝ f ⬝ g) :=
  .ap (.ap (.ap (.ap (.ap p (.refl _)) (.refl _)) (.refl _)) (.refl _)) (.refl _)

theorem sel0 {k : T 1} (ek : Erases k) (a b : T 1) :
    Conv (selector k 0 ⬝ a ⬝ b) a := by
  simpa [selector] using ek a b

theorem sel1 {k : T 1} (ek : Erases k) (a b c : T 1) :
    Conv (selector k 1 ⬝ a ⬝ b ⬝ c) b := by
  have q : Conv (selector k 1 ⬝ a) k := by
    simpa [selector] using ek k a
  exact (app2 q b c).trans (ek b c)

theorem sel2 {k : T 1} (ek : Erases k) (a b c d : T 1) :
    Conv (selector k 2 ⬝ a ⬝ b ⬝ c ⬝ d) c := by
  have q : Conv (selector k 2 ⬝ a) (selector k 1) := by
    simpa [selector] using ek (selector k 1) a
  exact (app3 q b c d).trans (sel1 ek b c d)

theorem sel3 {k : T 1} (ek : Erases k) (a b c d e : T 1) :
    Conv (selector k 3 ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e) d := by
  have q : Conv (selector k 3 ⬝ a) (selector k 2) := by
    simpa [selector] using ek (selector k 2) a
  exact (app4 q b c d e).trans (sel2 ek b c d e)

theorem sel4 {k : T 1} (ek : Erases k) (a b c d e f : T 1) :
    Conv (selector k 4 ⬝ a ⬝ b ⬝ c ⬝ d ⬝ e ⬝ f) e := by
  have q : Conv (selector k 4 ⬝ a) (selector k 3) := by
    simpa [selector] using ek (selector k 3) a
  exact (app5 q b c d e f).trans (sel3 ek b c d e f)

theorem c5_read1 {k : T 1} (ek : Erases k) (a b c d e : T 1) :
    Conv (c5 (selector k 1) a b c d e) b := by
  let s := selector k 1
  let b1 := s ⬝ (s ⬝ (s ⬝ (s ⬝ a)))
  let e2 := s ⬝ s
  let b2 := e2 ⬝ (e2 ⬝ (e2 ⬝ b))
  let e3 := s ⬝ s ⬝ s
  let b3 := e3 ⬝ (e3 ⬝ c)
  let e4 := s ⬝ s ⬝ s ⬝ s
  let b4 := e4 ⬝ d
  change Conv ((s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ b4 ⬝ e) ⬝ s) b
  have q0 := sel1 ek b1 b2 b3
  have q1 : Conv (b2 ⬝ b4 ⬝ e ⬝ s) (e2 ⬝ (e2 ⬝ b) ⬝ e ⬝ s) := by
    have q := sel1 ek s (e2 ⬝ (e2 ⬝ b)) b4
    simpa [b2] using app2 q e s
  have q2 : Conv (e2 ⬝ (e2 ⬝ b) ⬝ e ⬝ s) ((e2 ⬝ b) ⬝ s) := by
    have q := sel1 ek s (e2 ⬝ b) e
    simpa using app1 q s
  have q3 : Conv ((e2 ⬝ b) ⬝ s) b := by
    simpa [e2] using sel1 ek s b s
  exact (app3 q0 b4 e s).trans (q1.trans (q2.trans q3))

theorem c5_read2 {k : T 1} (ek : Erases k) (a b c d e : T 1) :
    Conv (c5 (selector k 2) a b c d e) c := by
  let s := selector k 2
  let b1 := s ⬝ (s ⬝ (s ⬝ (s ⬝ a)))
  let e2 := s ⬝ s
  let b2 := e2 ⬝ (e2 ⬝ (e2 ⬝ b))
  let e3 := s ⬝ s ⬝ s
  let b3 := e3 ⬝ (e3 ⬝ c)
  let e4 := s ⬝ s ⬝ s ⬝ s
  let b4 := e4 ⬝ d
  change Conv ((s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ b4 ⬝ e) ⬝ s) c
  have q0 := sel2 ek b1 b2 b3 b4
  have q1 : Conv (b3 ⬝ e ⬝ s) (e3 ⬝ c ⬝ s) := by
    have q := sel2 ek s s (e3 ⬝ c) e
    simpa [b3] using app1 q s
  have q2 : Conv (e3 ⬝ c ⬝ s) c := by
    simpa [e3] using sel2 ek s s c s
  exact (app2 q0 e s).trans (q1.trans q2)

theorem c5_read3 {k : T 1} (ek : Erases k) (a b c d e : T 1) :
    Conv (c5 (selector k 3) a b c d e) d := by
  let s := selector k 3
  let b1 := s ⬝ (s ⬝ (s ⬝ (s ⬝ a)))
  let e2 := s ⬝ s
  let b2 := e2 ⬝ (e2 ⬝ (e2 ⬝ b))
  let e3 := s ⬝ s ⬝ s
  let b3 := e3 ⬝ (e3 ⬝ c)
  let e4 := s ⬝ s ⬝ s ⬝ s
  let b4 := e4 ⬝ d
  change Conv ((s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ b4 ⬝ e) ⬝ s) d
  have q0 := sel3 ek b1 b2 b3 b4 e
  have q0' := app1 q0 s
  have q1 : Conv (b4 ⬝ s) (e4 ⬝ d ⬝ s) := by
    exact .refl _
  have q2 : Conv (e4 ⬝ d ⬝ s) d := by
    simpa [e4] using sel3 ek s s s d s
  exact q0'.trans (q1.trans q2)

theorem c5_read4 {k : T 1} (ek : Erases k) (a b c d e : T 1) :
    Conv (c5 (selector k 4) a b c d e) e := by
  let s := selector k 4
  let b1 := s ⬝ (s ⬝ (s ⬝ (s ⬝ a)))
  let e2 := s ⬝ s
  let b2 := e2 ⬝ (e2 ⬝ (e2 ⬝ b))
  let e3 := s ⬝ s ⬝ s
  let b3 := e3 ⬝ (e3 ⬝ c)
  let e4 := s ⬝ s ⬝ s ⬝ s
  let b4 := e4 ⬝ d
  change Conv ((s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ b4 ⬝ e) ⬝ s) e
  exact sel4 ek b1 b2 b3 b4 e s

theorem c4_op0 {k : T 1} (ek : Erases k) (a b c d : T 1) :
    Conv (c4 (selector k 0) a b c d) a := by
  let s := selector k 0
  let b1 := s ⬝ (s ⬝ (s ⬝ a))
  let e2 := s ⬝ s
  let b2 := e2 ⬝ (e2 ⬝ b)
  let e3 := s ⬝ s ⬝ s
  let b3 := e3 ⬝ c
  change Conv ((s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ d) ⬝ s) a
  have q0 := sel0 ek b1 b2
  have q1 : Conv (b1 ⬝ b3 ⬝ d ⬝ s) (k ⬝ (k ⬝ a) ⬝ d ⬝ s) := by
    have q := ek (k ⬝ (k ⬝ a)) b3
    simpa [s, selector, b1] using app2 q d s
  have q2 : Conv (k ⬝ (k ⬝ a) ⬝ d ⬝ s) (k ⬝ a ⬝ s) := by
    exact app1 (ek (k ⬝ a) d) s
  exact (app3 q0 b3 d s).trans (q1.trans (q2.trans (ek a s)))

theorem c4_op1 {k : T 1} (ek : Erases k) (a b c d : T 1) :
    Conv (c4 (selector k 1) a b c d) b := by
  let s := selector k 1
  let b1 := s ⬝ (s ⬝ (s ⬝ a))
  let e2 := s ⬝ s
  let b2 := e2 ⬝ (e2 ⬝ b)
  let e3 := s ⬝ s ⬝ s
  let b3 := e3 ⬝ c
  change Conv ((s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ d) ⬝ s) b
  have q0 := sel1 ek b1 b2 b3
  have q1 : Conv (b2 ⬝ d ⬝ s) (e2 ⬝ b ⬝ s) := by
    have q := sel1 ek s (e2 ⬝ b) d
    simpa [b2] using app1 q s
  have q2 : Conv (e2 ⬝ b ⬝ s) b := by
    simpa [e2] using sel1 ek s b s
  exact (app2 q0 d s).trans (q1.trans q2)

theorem c4_op2 {k : T 1} (ek : Erases k) (a b c d : T 1) :
    Conv (c4 (selector k 2) a b c d) c := by
  let s := selector k 2
  let b1 := s ⬝ (s ⬝ (s ⬝ a))
  let e2 := s ⬝ s
  let b2 := e2 ⬝ (e2 ⬝ b)
  let e3 := s ⬝ s ⬝ s
  let b3 := e3 ⬝ c
  change Conv ((s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ d) ⬝ s) c
  have q0 := sel2 ek b1 b2 b3 d
  have q0' := app1 q0 s
  have q1 : Conv (b3 ⬝ s) (e3 ⬝ c ⬝ s) := by
    exact .refl _
  have q2 : Conv (e3 ⬝ c ⬝ s) c := by
    simpa [e3] using sel2 ek s s c s
  exact q0'.trans (q1.trans q2)

theorem c4_op3 {k : T 1} (ek : Erases k) (a b c d : T 1) :
    Conv (c4 (selector k 3) a b c d) d := by
  let s := selector k 3
  let b1 := s ⬝ (s ⬝ (s ⬝ a))
  let e2 := s ⬝ s
  let b2 := e2 ⬝ (e2 ⬝ b)
  let e3 := s ⬝ s ⬝ s
  let b3 := e3 ⬝ c
  change Conv ((s ⬝ b1 ⬝ b2 ⬝ b3 ⬝ d) ⬝ s) d
  exact sel3 ek b1 b2 b3 d s

theorem output_eq (t v w x h : T 1) : output t v w x h = outTerm t v w x h := by
  rfl

theorem outer_erase {k : T 1} (ek : Erases k) (t v w x : T 1) :
    Conv (c5 k (pTerm t v w x k) t v w x) (pTerm t v w x k) := by
  let p := pTerm t v w x k
  let b1 := k ⬝ (k ⬝ (k ⬝ (k ⬝ p)))
  let e2 := k ⬝ k
  let b2 := e2 ⬝ (e2 ⬝ (e2 ⬝ t))
  let e3 := k ⬝ k ⬝ k
  let b3 := e3 ⬝ (e3 ⬝ v)
  let e4 := k ⬝ k ⬝ k ⬝ k
  let b4 := e4 ⬝ w
  change Conv ((k ⬝ b1 ⬝ b2 ⬝ b3 ⬝ b4 ⬝ x) ⬝ k) p
  have q0 := ek b1 b2
  have q1 : Conv (b1 ⬝ b3 ⬝ b4 ⬝ x ⬝ k)
      (k ⬝ (k ⬝ (k ⬝ p)) ⬝ b4 ⬝ x ⬝ k) := by
    have q := ek (k ⬝ (k ⬝ (k ⬝ p))) b3
    simpa [b1] using app3 q b4 x k
  have q2 : Conv (k ⬝ (k ⬝ (k ⬝ p)) ⬝ b4 ⬝ x ⬝ k)
      (k ⬝ (k ⬝ p) ⬝ x ⬝ k) := by
    exact app2 (ek (k ⬝ (k ⬝ p)) b4) x k
  have q3 : Conv (k ⬝ (k ⬝ p) ⬝ x ⬝ k) (k ⬝ p ⬝ k) := by
    exact app1 (ek (k ⬝ p) x) k
  exact (app4 q0 b3 b4 x k).trans
    (q1.trans (q2.trans (q3.trans (ek p k))))

theorem read1 {k : T 1} (ek : Force.Erases k) (t v w x : T 1) :
    Conv (output t v w x (selector k 1)) t := by
  rw [output_eq, ← c5_eq_outTerm]
  exact c5_read1 ek (pTerm t v w x (selector k 1)) t v w x

theorem read2 {k : T 1} (ek : Force.Erases k) (t v w x : T 1) :
    Conv (output t v w x (selector k 2)) v := by
  rw [output_eq, ← c5_eq_outTerm]
  exact c5_read2 ek (pTerm t v w x (selector k 2)) t v w x

theorem read3 {k : T 1} (ek : Force.Erases k) (t v w x : T 1) :
    Conv (output t v w x (selector k 3)) w := by
  rw [output_eq, ← c5_eq_outTerm]
  exact c5_read3 ek (pTerm t v w x (selector k 3)) t v w x

theorem read4 {k : T 1} (ek : Force.Erases k) (t v w x : T 1) :
    Conv (output t v w x (selector k 4)) x := by
  rw [output_eq, ← c5_eq_outTerm]
  exact c5_read4 ek (pTerm t v w x (selector k 4)) t v w x

theorem op1 {k : T 1} (ek : Force.Erases k) (v w x : T 1) :
    Conv (output (selector k 0) v w x k) (w ⬝ x) := by
  rw [output_eq, ← c5_eq_outTerm]
  have inner : Conv (pTerm (selector k 0) v w x k) (w ⬝ x) := by
    rw [← c4_eq_pTerm]
    exact c4_op0 ek (w ⬝ x) (v ⬝ w ⬝ x) w
      ((v ⬝ x ⬝ k) ⬝ (w ⬝ x ⬝ k) ⬝ k)
  exact (outer_erase ek (selector k 0) v w x).trans inner

theorem op2 {k : T 1} (ek : Force.Erases k) (v w x : T 1) :
    Conv (output (selector k 1) v w x k) (v ⬝ w ⬝ x) := by
  rw [output_eq, ← c5_eq_outTerm]
  have inner : Conv (pTerm (selector k 1) v w x k) (v ⬝ w ⬝ x) := by
    rw [← c4_eq_pTerm]
    exact c4_op1 ek (w ⬝ x) (v ⬝ w ⬝ x) w
      ((v ⬝ x ⬝ k) ⬝ (w ⬝ x ⬝ k) ⬝ k)
  exact (outer_erase ek (selector k 1) v w x).trans inner

theorem op3 {k : T 1} (ek : Force.Erases k) (v w x : T 1) :
    Conv (output (selector k 2) v w x k) w := by
  rw [output_eq, ← c5_eq_outTerm]
  have inner : Conv (pTerm (selector k 2) v w x k) w := by
    rw [← c4_eq_pTerm]
    exact c4_op2 ek (w ⬝ x) (v ⬝ w ⬝ x) w
      ((v ⬝ x ⬝ k) ⬝ (w ⬝ x ⬝ k) ⬝ k)
  exact (outer_erase ek (selector k 2) v w x).trans inner

theorem op4 {k : T 1} (ek : Force.Erases k) (v w x : T 1) :
    Conv (output (selector k 3) v w x k)
      ((v ⬝ x ⬝ k) ⬝ (w ⬝ x ⬝ k) ⬝ k) := by
  rw [output_eq, ← c5_eq_outTerm]
  have inner : Conv (pTerm (selector k 3) v w x k)
      ((v ⬝ x ⬝ k) ⬝ (w ⬝ x ⬝ k) ⬝ k) := by
    rw [← c4_eq_pTerm]
    exact c4_op3 ek (w ⬝ x) (v ⬝ w ⬝ x) w
      ((v ⬝ x ⬝ k) ⬝ (w ⬝ x ⬝ k) ⬝ k)
  exact (outer_erase ek (selector k 3) v w x).trans inner

end FrontierResearch.TriadSelect

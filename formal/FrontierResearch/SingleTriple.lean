import FrontierResearch.SingleRear

/-! An odd wrapper permits composition of three functions. At even
head arity this also gives a pair constructor with a final K operand. -/
namespace FrontierResearch.SingleTriple
open T SingleWire SingleLength SingleRear
open SingleShape (Block)
open SingleRetract (eval degrees)
open SingleSeries (pad old_pad)

structure Kit (r : Block) where
  e : T 1
  keep : Known r e
  three : Wraps e 3
  d : T 1
  old : Known r d
  more : Wraps d (degrees r + 1)

variable {r : Block} {a b c : T 1}

theorem obtain_kit (t : Depth r 3) (eq : degrees r = 2*i) : Nonempty (Kit r) := by
  have o : Depth r (degrees r+1) := by rw [eq]; exact odd t i
  obtain ⟨e,h,v⟩ := t
  obtain ⟨d,p,w⟩ := o
  exact ⟨⟨e,h,v,d,p,w⟩⟩

variable (s : Kit r)

def G (s : Kit r) (f g h : T 1) := W r h (W r g (W r f s.e))

theorem oldG (f : Known r a) (g : Known r b) (h : Known r c) : Known r (G s a b c) :=
  known h (known g (known f s.keep))

theorem triple (f g h x : T 1) :
    Conv (G s f g h ⬝ x) (f ⬝ (g ⬝ (h ⬝ x))) := by
  have z := (act r h (W r g (W r f s.e)) x).trans ((push (act _ _ _ _) _).trans
    (push (push (act _ _ _ _) _) _))
  exact remove 3 0 (before (extra (extra (extra (.same (s.three _)) _) _) _) z)

def B (s : Kit r) := W r k (W r k s.e)
def L (s : Kit r) (a : T 1) := W r (U r) (box r (B s) (pad (degrees r) a))

theorem oldB : Known r (B s) := known (old_k _) (known (old_k _) s.keep)

theorem oldL (h : Known r a) : Known r (L s a) :=
  known (old_u _) (box_old (oldB s) (old_pad _ h))

theorem turn (a x : T 1) : Conv (L s a ⬝ x) (x ⬝ a) := by
  have p := (act r (U r) (box r (B s) (pad (degrees r) a)) x).trans
    (push (unbox r _ _ _) _)
  have q := (arg (W r x (B s)) (SingleTail.unpad r a)).trans (triple s k k x a)
  exact p.trans ((push (push q _) _).trans ((push (k_two _ _) _).trans (k_two _ _)))

def A (s : Kit r) := G s (U r) (U r ⬝ U r) (G s (U r ⬝ (U r ⬝ (k ⬝ B s))) (U r) s.d)
def H (s : Kit r) := W r (L s k) s.e
def C (s : Kit r) := G s (U r ⬝ A s) (U r ⬝ L s (H s)) (L s s.e)
def P (s : Kit r) := G s (C s) (U r) (A s)

theorem oldA : Known r (A s) :=
  oldG s (old_u _) (old_ap (old_u _) (old_u _))
    (oldG s (old_ap (old_u _) (old_ap (old_u _) (old_ap (old_k _) (oldB s)))) (old_u _) s.old)

theorem oldH : Known r (H s) := known (oldL s (old_k _)) s.keep

theorem oldC : Known r (C s) :=
  oldG s (old_ap (old_u _) (oldA s)) (old_ap (old_u _) (oldL s (oldH s))) (oldL s s.keep)

theorem oldP : Known r (P s) := oldG s (oldC s) (old_u _) (oldA s)

theorem first (z : T 1) : Conv (A s ⬝ z) (U r ⬝ L s z) := by
  have v := (triple s (U r ⬝ (U r ⬝ (k ⬝ B s))) (U r) s.d z).trans
    (arg _ (arg _ (s.more z)))
  exact (triple s _ _ _ _).trans (arg _ (arg _ v))

theorem start (z : T 1) : Conv (P s ⬝ z) (G s (A s ⬝ z) (L s (H s)) (A s)) :=
  (triple s _ _ _ _).trans ((triple s _ _ _ _).trans (arg _ (arg _ (turn s _ _))))

theorem middle (z a : T 1) : Conv (P s ⬝ z ⬝ a) (G s (L s k) (L s a) (L s z)) :=
  (push (start s z) a).trans ((triple s _ _ _ _).trans
    (.ap (first s z) ((turn s _ _).trans (push (first s a) _))))

theorem pair (z a f : T 1) : Conv (P s ⬝ z ⬝ a ⬝ f) (f ⬝ z ⬝ a ⬝ k) :=
  (push (middle s z a) f).trans ((triple s _ _ _ _).trans
    ((turn s _ _).trans (push ((turn s _ _).trans (push (turn s _ _) _)) _)))

end FrontierResearch.SingleTriple

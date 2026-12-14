import FrontierResearch.SingleSchedule

/-! Remove one outer U per step and keep the residual operands explicit. The induction preserves a predicate on the unused controls. -/
namespace FrontierResearch.SingleStrip
open T SingleWire SingleList SingleGrid
open SingleSeries (pad iter)

open SingleDeck SingleSchedule SingleLift SingleRamp

def All (p : T 1 → Prop) (l : Terms) := ∀ x ∈ l, p x

theorem join {p : T 1 → Prop} {l t : Terms} (a : All p l) (b : All p t) :
    All p (l ++ t) := by
  intro x h
  rcases List.mem_append.mp h with e | e
  · exact a x e
  · exact b x e

theorem same {p : T 1 → Prop} {x : T 1} (v : p x) (i : Nat) :
    All p (copies x i) := by
  intro y h
  exact (List.mem_replicate.mp h).2.symm ▸ v

theorem peelOne (s : Counts) (x y v : T 1) :
    Conv (U s 0 ⬝ y ⬝ select s x 0 ⬝ v) (x ⬝ y ⬝ y) := by
  have u := SingleGrid.run s 0 y (select s x 0) v
  rw [ends] at u
  refine u.trans ?_
  exact pairEnd (p := x) (d := s.R-1) (l := iter y v s.J :: copies y (s.R-2)) y
    (by rw [List.length_cons,size]; have := s.two; omega)

theorem peelMore (s : Counts) (x y v w : T 1) (n : Nat) :
    Conv (U s 0 ⬝ y ⬝ select s x (n+1) ⬝ v ⬝ w)
      (app (y ⬝ select s x n) (copies (k ⬝ select s x n) s.R)) := by
  have u := SingleGrid.run s 0 y (select s x (n+1)) v
  rw [SingleGrid.final] at u
  have e : (iter y v s.J :: copies y (s.R-1)).length = s.R := by
    rw [List.length_cons,size,back]
  have q := skip (U s 0 ⬝ (k ⬝ select s x n)) e [y]
  refine (Conv.ap (u.trans q) (.refl w)).trans ?_
  exact (SingleGrid.run s 0 (k ⬝ select s x n) y w).trans
    (lift (.ap (.refl _) (use_first s _ _)) _)

theorem peelAll (s : Counts) (x y : T 1) (p : T 1 → Prop)
    (hp : ∀ n, p (k ⬝ select s x n)) (n : Nat) (t : Terms)
    (h : 2 ≤ t.length) (v : All p t) :
    ∃ l : Terms, l.length+1 = t.length + n*(s.R-2) ∧ All p l ∧
      Conv (app (iter (U s 0) y (n+1)) (select s x n :: t)) (app (x ⬝ y ⬝ y) l) := by
  induction n generalizing t with
  | zero =>
    obtain ⟨a,t,rfl⟩ := nonempty (l := t) (by omega)
    exact ⟨t,by rw [Nat.zero_mul,Nat.add_zero,List.length_cons],fun _ e => v _ (.tail _ e),
      lift (peelOne s x y a) _⟩
  | succ n ih =>
    obtain ⟨a,b,t,rfl⟩ := two h
    have w := s.two
    have e := join (same (hp n) s.R) (t := t) (fun _ j => v _ (.tail _ (.tail _ j)))
    obtain ⟨l,q,u,r⟩ := ih _ (by rw [List.length_append,size]; omega) e
    refine ⟨l,?_,u,?_⟩
    · rw [List.length_append,size] at q
      rw [List.length_cons,List.length_cons,Nat.succ_mul]
      omega
    · exact (take (peelMore s x (iter (U s 0) y (n+1)) a b n) t).trans r

def Fix (g x : T 1) := Conv (g ⬝ x) g

theorem stable {g : T 1} {t : Terms} (h : All (Fix g) t) : Conv (app g t) g := by
  induction t with
  | nil => exact .refl _
  | cons a t ih =>
    exact (lift (h a (.head _)) t).trans (ih fun _ e => h _ (.tail _ e))

def receiver (s : Counts) :=
  W s 0 (U s 0) (U s 0 ⬝ (k ⬝ select s (U s 0) (s.J-1)))

theorem closed (s : Counts) : Known s 0 (receiver s) :=
  SingleMany.old_call (old_u _)
    (old_ap (old_u _) (old_ap (old_k _) (SingleSchedule.known _ (old_u _) _)))

theorem start (s : Counts) (z : T 1) :
    Conv (receiver s ⬝ F s z) (G s (F s z)) := by
  let d := select s (U s 0) (s.J-1)
  let y := iter (U s 0) (F s z) s.J
  have u := SingleGrid.run s 0 (U s 0) (U s 0 ⬝ (k ⬝ d)) (F s z)
  rw [SingleGrid.first,app] at u
  let t := copies (k ⬝ d) s.R ++ copies (U s 0) (s.R-1)
  have e : Conv (receiver s ⬝ F s z) (app y (d :: t)) := by
    rw [app,show t = _ ++ _ from rfl,append]
    refine u.trans (lift ?_ _)
    exact (SingleGrid.run s 0 (k ⬝ d) y (U s 0)).trans
      (lift (.ap (.refl _) (use_first s _ _)) _)
  have j := s.one
  have r := s.two
  have f : All (Fix (G s (F s z))) t :=
    join (same (p := Fix _) (resetB s z _) _) (same (p := Fix _) (resetU s z) _)
  obtain ⟨l,_,g,w⟩ := peelAll s (U s 0) (F s z) _ (resetB s z) (s.J-1) t
    (by unfold t; rw [List.length_append,size,size]; omega) f
  rw [show s.J-1+1 = s.J by omega] at w
  exact e.trans (w.trans (stable g))

end FrontierResearch.SingleStrip

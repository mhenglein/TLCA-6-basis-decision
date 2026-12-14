import FrontierResearch.SingleNaked

/-! A failed prefix or a zero total forces LD at the beginning or DD somewhere. The impossibility of a bare result propagates out through the remaining letters on old stacks. -/
namespace FrontierResearch.SingleClash
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleWord SingleStation SingleBare SingleNaked SingleBalance
open SingleShape (Block dot)

inductive Clash : Word → Prop
  | initial : Clash (.D .start)
  | twice : Clash (.D (.D w))
  | L : Clash w → Clash (.L w)
  | D : Clash w → Clash (.D w)

theorem inspect (w : Word) : Clash w ∨ ∃ n, score w = some (n+1) ∧
    (n = 0 → w = .start ∨ ∃ v, w = .D v) := by
  induction w with
  | start => exact .inr ⟨0,rfl,fun _ => .inl rfl⟩
  | L w ih =>
    rcases ih with h | ⟨n,q,_⟩
    · exact .inl (.L h)
    · exact .inr ⟨n+1,by rw [score,q];rfl,fun g => nomatch g⟩
  | D w ih =>
    rcases ih with h | ⟨n,q,t⟩
    · exact .inl (.D h)
    cases n with
    | zero =>
      rcases t rfl with rfl|⟨_,rfl⟩
      · exact .inl .initial
      · exact .inl .twice
    | succ n => exact .inr ⟨n,by rw [score,q],fun _ => .inr ⟨w,rfl⟩⟩

theorem forced (b : Bad w) : Clash w := by
  rcases inspect w with v | ⟨n,h,_⟩
  · exact v
  · cases b _ h

theorem lift (g : Cold c p) (v : Store p q) : Cold c q := by
  intro l a h
  obtain ⟨_,t⟩ := count h
  obtain ⟨r,_,e,_,j⟩ := SingleExtract.extract t (apply_old v a)
  exact g r e (path j)

theorem initial (s : Network) : Dead s.c (.u ⋄ X ⋄ .u) := by
  intro l h
  cases l with
  | nil => exact noEmpty .u2 h
  | cons v t =>
    have a := SingleVisible.switch (SingleVisible.eqn (Path.more (action s X .u v) .done)) (l := t) h
    rw [← stack_append] at a
    obtain ⟨x,l,r,e⟩ := second s X v
    rw [e,List.cons_append,List.cons_append,stack,stack] at a
    generalize r ++ t = w at a
    cases w with
    | nil => exact noEmpty .u2 a
    | cons y w =>
      have q := SingleVisible.switch (SingleVisible.eqn (Path.more (action s x (stack X l) y)
        .done)) (l := w) a
      rw [← stack_append,← stack_append] at q
      have g := congrArg List.length (noArgs q)
      rw [List.length_append,List.length_append,length,List.length_nil] at g
      omega

theorem cold (s : Network) (v : ∀ q, Cold s.c (form .u X q ⋄ .u ⋄ .u))
    (h : Clash w) : Cold s.c (form .u X w) := by
  induction h with
  | initial => exact fun l _ => initial s l
  | twice => exact v _
  | L _ ih => exact lift ih (.ap (.plain trivial) .source)
  | D _ ih => exact lift ih (.ap .source (.plain trivial))

end FrontierResearch.SingleClash

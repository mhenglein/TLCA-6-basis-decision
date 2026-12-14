import FrontierResearch.SingleClash

/-! Three internal arguments on U suffice to keep the external stack untouched when each call supplies at least three. The internal leaves are U and X. -/
namespace FrontierResearch.SingleSeal
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleWord SingleStation SingleBare
open SingleShape (Block dot)

inductive Inside : Raw → Prop
  | u : Inside .u
  | x : Inside X
  | ap : Inside p → Inside q → Inside (p ⋄ q)

theorem formInside (a : Inside p) (b : Inside q) (w : Word) : Inside (form p q w) := by
  induction w with
  | start => exact .ap a b
  | L _ ih => exact .ap a ih
  | D _ ih => exact .ap ih a

theorem fillInside (a : Inside p) (ts : List Block) : Every Inside (fill p ts) := by
  intro t h
  obtain ⟨d,ht,rfl⟩ := List.mem_map.mp h
  clear h ht
  induction d with
  | leaf => exact a
  | fork _ _ g v => exact .ap g v

theorem append (a : Every Inside l) (b : Every Inside t) : Every Inside (l ++ t) := by
  intro x h
  rcases List.mem_append.mp h with u | u
  · exact a x u
  · exact b x u

theorem all (ps ts : List Block) (w : Word) (a : Inside p) (b : Inside q) :
    Every Inside (supply (net ps w ts) p q) :=
  append (fillInside a ps) (push (formInside a b _) (push a (fillInside a ts)))

theorem many (ps ts : List Block) (w : Word) (h : 1 ≤ ps.length+ts.length) (p q : Raw) :
    3 ≤ (supply (net ps w ts) p q).length := by
  rw [length]
  change 3 ≤ (fill p ps).length + (ts.length+2)
  rw [fill,List.length_map]
  omega

theorem sealed (ps ts : List Block) (w : Word) (h : 1 ≤ ps.length+ts.length)
    (a : Inside p) (b : Every Inside l) (d : 3 ≤ l.length)
    (v : End (rule ps w ts) (stack p (l ++ t)) n) : False := by
  induction n using Nat.strongRecOn generalizing p l with
  | ind n ih =>
    induction a generalizing l with
    | x =>
      have q := congrArg List.length (noArgs (path v))
      rw [List.length_append,List.length_nil] at q
      omega
    | ap _ e f _ =>
      exact f (push e b) (by rw [List.length_cons];omega) v
    | u =>
      let s := net ps w ts
      match l with
      | [] | [_] | [_,_] => contradiction
      | a :: p :: z :: r =>
        obtain ⟨ha,b1⟩ := pop b
        obtain ⟨hp,b2⟩ := pop b1
        obtain ⟨hz,br⟩ := pop b2
        obtain ⟨i,rfl,g⟩ := SingleVisible.drop (action s a p z) (l := r ++ t) v
        rw [← stack_append,← List.append_assoc] at g
        exact ih i (Nat.lt_succ_self _) hp (append (all ps ts w ha hz) br)
          (by rw [List.length_append];have := many ps ts w h a z;omega) g

theorem stop (ps ts : List Block) (w : Word) (h : 1 ≤ ps.length+ts.length) (a : Inside p) :
    Dead (rule ps w ts) (.u ⋄ p ⋄ .u ⋄ .u) := by
  intro t v
  obtain ⟨n,e⟩ := count v
  exact sealed ps ts w h .u (push a (push .u (push .u (nil _)))) (t := t) (Nat.le_refl 3) e

theorem twice (ps ts : List Block) (w : Word) (h : 1 ≤ ps.length+ts.length) (y : Word) :
    Dead (rule ps w ts) (form .u X y ⋄ .u ⋄ .u) := by
  induction y with
  | start => exact stop ps ts w h .x
  | L q _ => exact stop ps ts w h (formInside .u .x q)
  | D _ ih => exact extend _ ih

theorem blocked (ps ts : List Block) (w : Word) (b : Bad w) (h : 1 ≤ ps.length+ts.length) :
    ¬ Complete (LastBlock.basis (rule ps w ts)) :=
  SingleNaked.blocked ps ts w b (SingleClash.cold (net ps w ts)
    (fun q l _ => twice ps ts w h q l) (SingleClash.forced b))

end FrontierResearch.SingleSeal

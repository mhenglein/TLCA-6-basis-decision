import FrontierResearch.SingleHitGrammar

/-! Reading from the outside in, each isolated D supplies a trigger to the preceding L. All the remaining entries reach head F. -/
namespace FrontierResearch.SingleHitEmit
open SingleTrace SingleStack SingleExtract
open TriadRows (Row)

open SingleHead (Hit Later hit_ap hit_step later_ap later_step no_hit)
open SingleValid (Large Avoids noF notF onX converge stable noLater falseBig)
open SingleYield (ap lift)
open SinglePairing (stack_hit back)
open SingleStation (Network)
open SingleWord (Word rule form net)
open SingleShape (dot)
open SingleArity (trans)

open SingleHitReplay (again)

open SingleHitValid (Safe Standard Exceptional fromValid prior)

open SingleHitGrammar (Starts row fire hit)

def Out (c : Row) (y p : Raw) (n : Nat) :=
  ∃ l : List Raw, l.length=n ∧ Every (Hit c) l ∧ Path c p (stack y l)

theorem join (h : Every (Hit c) l) (v : Every (Hit c) t) : Every (Hit c) (l++t) := by
  intro a m
  rcases List.mem_append.mp m with j|j
  · exact h a j
  exact v a j

theorem tail (h : Out c y p n) (v : Every (Hit c) t) : Out c y (stack p t) (n+t.length) := by
  obtain ⟨l,m,u,d⟩ := h
  exact ⟨l++t,by rw [List.length_append,m],join u v,by rw [stack_append];exact lift d t⟩

theorem before (v : Path c p q) (h : Out c y q n) : Out c y p n := by
  obtain ⟨l,m,u,d⟩ := h
  exact ⟨_,m,u,SingleArity.trans v d⟩

theorem fireB (h : Path (row w) a .u) (v y z : Raw) :
    Path (row w) (a ⋄ v ⋄ y ⋄ z) (y ⋄ form v z w ⋄ v ⋄ v) :=
  SingleArity.trans (lift h [v,y,z]) (.more (fire w _ _ _) .done)

theorem stock (h : Path (row w) a .u) (e : Path (row w) v F) (r : Starts t)
    (y z : Raw) (i : Hit (row w) z) :
    Out (row w) y (form (a ⋄ v) y t ⋄ z)
      (SingleSpelling.lefts t*2+SingleSpelling.rights t+1) := by
  have u : Hit (row w) v := ⟨_,e,rfl⟩
  have j := push u (push u (nil (Hit (row w))))
  induction r generalizing z with
  | base =>
    have k := push u (push u (push i (nil (Hit (row w)))))
    let g := form v (a ⋄ v) w
    have m : Out (row w) y (a ⋄ v ⋄ y ⋄ g) 3 :=
      ⟨[form v g w,v,v],rfl,push (hit e _ _) j,fireB h _ _ _⟩
    exact before (ap (fireB h v (a ⋄ v ⋄ y) (a ⋄ v)) z) (tail m k)
  | @left t _ ih =>
    rw [SingleSpelling.lefts,SingleSpelling.rights,Nat.succ_mul,
      Nat.add_right_comm (SingleSpelling.lefts t*2) 2, Nat.add_right_comm _ 2 1]
    exact before (fireB h v _ z) (tail (ih _ (hit e w z)) j)
  | @pair t _ ih =>
    have k := push u (push u (push i (nil (Hit (row w)))))
    have g := tail (ih _ (hit e w (a ⋄ v))) k
    have m : (SingleSpelling.lefts (.D (.L t))*2+SingleSpelling.rights (.D (.L t))+1) =
        SingleSpelling.lefts t*2+SingleSpelling.rights t+1+3 := by
      rw [SingleSpelling.lefts,SingleSpelling.lefts,SingleSpelling.rights,SingleSpelling.rights,Nat.succ_mul]
      omega
    rw [m]
    exact before (ap (fireB h v _ (a ⋄ v)) z) g

def count (w : Word) := SingleSpelling.lefts w*2+SingleSpelling.rights w+1

theorem emit (h : Path (row (.L w)) a .u) (e : Path (row (.L w)) v F) (r : Starts w)
    (y z : Raw) :
    Out (row (.L w)) y (run v (form (a ⋄ v) y w) z (row (.L w))) (count (.L w)) := by
  have u : Hit (row (.L w)) v := ⟨_,e,rfl⟩
  rw [SingleHitGrammar.eq,count,SingleSpelling.lefts,SingleSpelling.rights,Nat.succ_mul,
    Nat.add_right_comm (SingleSpelling.lefts w*2) 2, Nat.add_right_comm _ 2 1]
  exact tail (stock h e r y _ (hit e (.L w) z)) (push u (push u (nil _)))

theorem all (h : Path (row (.L w)) a .u) (e : Path (row (.L w)) v F) (r : Starts w)
    (y z : Raw) :
    Out (row (.L w)) y (form (a ⋄ v) y (.L w) ⋄ z) (count (.L w)) :=
  before (SingleArity.trans (lift h [v,form (a ⋄ v) y w,z]) (.more .u .done)) (emit h e r y z)

end FrontierResearch.SingleHitEmit

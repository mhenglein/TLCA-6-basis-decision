import FrontierResearch.SingleZeroMarked

/-! Once the new F appears as Q, begin the word with F at the previous layer. The startup index compensates for the increment of this layer. -/
namespace FrontierResearch.SingleZeroStart
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleBlankBase (Layers)
open SingleSpot (Hit)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (Acts)
variable {v : Layers}
open SingleZeroFrame (Frame W0 I pos big wide)
variable {b : Frame s}
open SingleZeroList (start special extra)
open SingleZeroEntries (high atI atPos)
open SingleDualList (useLast)
open SingleZeroResponse (Sends)

def Head (b : Frame s) (a : T 1) :=
  ∃ t, t.length=W0 b+b.n-1 ∧ Conv a (app (start b) t) ∧
    (2<b.n → Hit t b.a (extra b)) ∧ (b.n=2 → Hit t b.a (special b))

theorem startAt (p : Sends b x f) (u : Acts a b.n) (n : 2 ≤ b.n) :
    Head b (spell f a s.w) := by
  obtain ⟨l,e,z,g⟩ := SingleZeroResponse.word p a s.w
  change l.length=W0 b at z
  have c := big b
  have m := wide b
  have i := high b
  obtain ⟨r,w⟩ := SingleDualList.head (SingleZeroList.first g)
  obtain ⟨y,t,rfl⟩ := SingleDeck.nonempty (l := r) (by rw [w,List.length_cons] at z;omega)
  obtain ⟨v,h,k⟩ := unpack (u (start b) y)
  have move {j} (q : Hit l (pos b) j) : Hit (v++t) b.a j := by
    have a := SingleSpot.cut q (d := 2) (m := pos b-2) (by omega)
    rw [w,List.drop_succ_cons,List.drop_succ_cons,List.drop_zero] at a
    exact SingleSpot.left v a (by unfold pos at *;omega)
  rw [w,List.length_cons,List.length_cons] at z
  refine ⟨v++t,by rw [List.length_append,h];omega,?_,fun h => move (atPos g h),?_⟩
  · rw [w] at e
    exact e.trans (SingleList.take k t)
  intro y
  have p := atI g
  have q : R s=2 := by rcases b.mode with m|⟨m,_⟩;omega;exact m
  rw [if_pos y,show I b=pos b by unfold I pos;rw [q,y]] at p
  exact move p

theorem again (h : Head b a) (p : 2<b.n) (e : t.length=b.n) (f : T 1) :
    Conv (app a t ⬝ f ⬝ f) f := by
  obtain ⟨l,i,r,k,m⟩ := h
  clear m
  have := high b
  have := wide b
  have := big b
  have j := SingleSpot.right (t++[f,f]) (k p)
  have g := useLast (j := W0 b+b.n-pos b-2) j
    (SingleDualList.further _ (SingleDualList.ends _ _))
    (by rw [List.length_append,List.length_append,List.length_cons,List.length_cons,List.length_nil]
        clear k j
        unfold pos at *;omega)
  rw [← List.append_assoc,append] at g
  exact (Conv.ap (.ap (SingleList.take r t) (.refl _)) (.refl _)).trans (g.trans (k_two _ _))

theorem once (h : Head b a) (p : b.n=2) (e : t.length=b.n+1) (f : T 1) :
    Conv (app a t ⬝ f) (k ⬝ f) := by
  obtain ⟨l,i,r,m,k⟩ := h
  clear m
  have := high b
  have := wide b
  have := big b
  have q : R s=2 := by rcases b.mode with m|⟨m,_⟩;omega;exact m
  have j := SingleSpot.right (t++[f]) (k p)
  have g := useLast (j := W0 b-I b+1) j
    (SingleDualList.further _ (SingleDualList.ends _ _))
    (by rw [List.length_append,List.length_append,List.length_cons,List.length_nil]
        clear k j
        unfold I at *;omega)
  rw [← List.append_assoc,append] at g
  exact (Conv.ap (SingleList.take r t) (.refl _)).trans g

end FrontierResearch.SingleZeroStart

import FrontierResearch.SingleZeroEntries

/-! The list emitted by F may depend on the argument. Retain its length, its fixed prefix and a distinguished occurrence later in the list. -/
namespace FrontierResearch.SingleZeroResponse
open T SingleWire SingleList SingleSpelling
open SingleWord (Word)
open SingleBlankBase (Layers)
open SingleSpot (Hit)
open SingleDualList (Ends)
variable {s : Spec} {w : Word} {a x y f p z : T 1} {l t : Terms}
open SingleBlankTrigger (cost)
variable {v : Layers}
open SingleBlankTrigger (fire)
open SingleZeroPeel (state)
open SingleZeroFrame (Frame W0 H index payload)
variable {b : Frame s}
open SingleZeroList (Table start restore)
open SingleZeroEntries (fourth)

def Sends (b : Frame s) (X f : T 1) := ∀ z,
  ∃ l, Conv (f ⬝ z) (app z l) ∧ l.length=b.N ∧ Table b l ∧ Hit l b.u (payload b X)

theorem word (p : Sends b x f) (y : T 1) (w : Word) :
    ∃ t, Conv (spell f y w) (app y t) ∧ t.length=cost w b.N ∧ Table b t := by
  induction w with
  | start =>
    obtain ⟨l,h,g,a,_⟩ := p y
    exact ⟨l,h,by rw [cost,lefts,rights,Nat.one_mul,Nat.add_zero,g],a⟩
  | L w ih =>
    obtain ⟨t,h,g,a⟩ := ih
    obtain ⟨l,r,d,_⟩ := p (spell f y w)
    refine ⟨t++l,r.trans (SingleList.take h _),?_,SingleZeroList.right a _⟩
    rw [List.length_append,g,d,cost,cost,lefts,rights,Nat.succ_mul];omega
  | D w ih =>
    obtain ⟨t,h,g,a⟩ := ih
    refine ⟨t++[f],SingleList.take h [f],?_,SingleZeroList.right a _⟩
    rw [List.length_append,g,List.length_cons,List.length_nil];rfl

structure Response (b : Frame s) (x f : T 1) (l : Terms) : Prop where
  len : l.length=H b
  table : Table b l
  ends : Ends l [f,f]
  back : b.n=2 → Hit l (W0 b+3) (restore b)
  out : Hit l (index b) (payload b x)

theorem respond (p : Sends b x f) (z : T 1) :
    ∃ l, Conv (state s f ⬝ z) (app z l) ∧ Response b x f l := by
  obtain ⟨t,h,g,a⟩ := word p z s.w
  change t.length=W0 b at g
  obtain ⟨l,r,d,m,u⟩ := p (spell f z s.w)
  have v := fire b.d.toScope f f z
  rw [← repeated] at v
  refine ⟨(t++l)++copies f (R s),v.trans (SingleList.take (r.trans (SingleList.take h _)) _),
    ?_,SingleZeroList.right (SingleZeroList.right a _) _,?_,?_,?_⟩
  · rw [List.length_append,List.length_append,g,d,size,H]
  · have := b.d.r
    rw [show R s=R s-2+2 by omega,SingleList.split]
    exact SingleDualList.further _ (SingleDualList.ends _ _)
  · exact fun n => SingleSpot.right _ (SingleSpot.left t (fourth m n) (by rw [g]))
  exact SingleSpot.right _ (SingleSpot.left t u (by rw [g,index]))

end FrontierResearch.SingleZeroResponse

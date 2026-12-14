import FrontierResearch.SingleCompose

/-! To implement identity we only need one particular depth of K.
Use the two periods of the set of available lengths. -/
namespace FrontierResearch.SinglePeriod
open T SingleWire SingleSeries SingleLength SingleAppend SingleShift
open LastBlock (basis)

theorem multiple {P : Nat → Prop} (a : Period P d) (h : d ∣ e) : Period P e := by
  obtain ⟨t,rfl⟩ := h
  exact fun _ => ⟨decrease (fun i => (a i).mp) t _,increase (fun i => (a i).mpr) t _⟩

theorem sum {P : Nat → Prop} (a : Period P d) (b : Period P e) : Period P (d+e) := by
  intro i
  rw [← Nat.add_assoc]
  exact (b _).trans (a i)

theorem periods (n m j : Nat) :
    Period (Reach n m (j+2)) (j+1) ∧ Period (Reach n m (j+2)) (m+2) := by
  obtain ⟨a,b⟩ := both (fun _ => SingleAppend.up (first n m (j+1))) (fun _ => down)
  have h := gcd_period _ _ b a
  rw [alignment] at h
  exact ⟨b,multiple h (Nat.gcd_dvd_right _ _)⟩

theorem depth (n m j : Nat) :
    ∃ a : T (n+1), Old (rule (m+2) (j+2)) a ∧ Wraps a ((j+2)*(m+1)+4) := by
  obtain ⟨p,q⟩ := periods n (m+2) j
  let M := (j+2)*(m+2)+1
  let s := (j+2)*(m+1)+4
  have r : Period (Reach n (m+2) (j+2)) (s+M) := by
    have eq : s+M = (j+1)*((m+1)+(m+2)) + ((m+2+2)+(m+2+2)) := by
      unfold s M
      rw [Nat.mul_add (j+1),Nat.succ_mul (j+1) (m+1),Nat.succ_mul (j+1) (m+2)]
      omega
    rw [eq]
    exact sum (multiple p (Nat.dvd_mul_right _ _)) (sum q q)
  apply height
  intro e div
  apply (r e).mp
  rw [show e+(s+M) = M+(e+s) by omega]
  exact (multiple p div M).mpr (first _ _ _)

theorem from_identity (m j : Nat)
    (id : ∀ n, ∃ i : T (n+1), Old (rule m (j+2)) i ∧ ∀ x, Conv (i ⬝ x) x) :
    Complete (basis (rule m (j+2))) := by
  apply enough _ (copy m (j+1))
  intro n
  obtain ⟨i,v,h⟩ := id n
  have z : Reach n m (j+2) 0 := ⟨i,v,fun x => .same (h x)⟩
  have all (e : Nat) : Reach n m (j+2) e := by
    induction e with
    | zero => exact z
    | succ e ih =>
      have r := SingleAppend.up z ih
      rw [Nat.mul_zero] at r
      exact r
  obtain ⟨L,l,f⟩ := exchange_of n m j all
  exact SingleCompose.build (L := L) l f v h

end FrontierResearch.SinglePeriod

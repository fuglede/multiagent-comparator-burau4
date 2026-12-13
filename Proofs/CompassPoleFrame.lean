import Proofs.CompassPoleEven

/-! Factor out the signed permutation before differentiating the conjugate. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def perm (d : ℤ) := if d = 0 then (1:Mat) else R0

structure Crossing (i n d : ℤ) : Prop where
  tag : d=0 ∨ d=1
  base : valueN (crossGen^i) = perm d
  low : linear (crossGen^i) = perm d * firstM n d
  last : quad (crossGen^i) 2 0 = (1-2*d)*(-n)

theorem crossing_even (n : ℤ) : Crossing (2*n) n 0 := by
  obtain ⟨v,l,q⟩ := even_jet n
  exact ⟨.inl rfl,v,by simpa [perm],by simpa⟩

theorem crossing_odd (n : ℤ) : Crossing (2*n+1) n 1 := by
  obtain ⟨v,l,q⟩ := even_jet n
  obtain ⟨u,t,r⟩ := cross_tables
  rw [add_comm]
  refine ⟨.inr rfl,?_,?_,?_⟩
  · rw [zpow_add,zpow_one,value_mulN,u,v,mul_one]; rfl
  · rw [zpow_add,zpow_one,linear_mul,u,v,t,l,mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [perm,R0,R1,firstM]; ring
  · rw [zpow_add,zpow_one,quad_mul,u,v,t,l,r,two_smul,mul_one]
    simp [R0,R1,R2,firstM,Matrix.vecMul,dotProduct,Fin.sum_univ_three,q]

theorem crossing (i : ℤ) : Crossing i (i/2) (i%2) := by
  by_cases e : i%2 = 0
  · rw [e]; convert crossing_even (i/2) using 1; omega
  · rw [show i%2 = 1 by omega]; convert crossing_odd (i/2) using 1; omega

def rate (i k : ℤ) := (1-2*(i%2))*k

def genM (n d e r : ℤ) : Mat :=
  !![-r*e,0,-2*n*(e-1);0,r*e,2*(n+d)*(e-1);-n*(1-e),(n+d)*(1-e),0]

theorem commute_gen (i k : ℤ) :
    crossGen^i * generator i k = axisGen^k * crossGen^i := by
  rw [generator,← mul_assoc,← mul_assoc,← zpow_add,add_neg_cancel,zpow_zero,one_mul]

theorem gen_base (i k : ℤ) : valueN (generator i k) = axis0 (parity k) := by
  have a := (crossing i).base
  have h := congrArg valueN (commute_gen i k)
  rw [value_mulN,value_mulN,(axis_tables k).1] at h
  have hc : axis0 (parity k)*valueN (crossGen^i) = valueN (crossGen^i)*axis0 (parity k) := by
    rw [a,perm]; split
    · simp
    · ext r s; fin_cases r <;> fin_cases s <;> simp [axis0,R0]
  have hi : valueN (crossGen^(-i))*valueN (crossGen^i) = 1 := by
    rw [← value_mulN,← zpow_add,neg_add_cancel,zpow_zero,neutral.base]
  rw [hc] at h
  simpa only [← mul_assoc,hi,one_mul] using congrArg (valueN (crossGen^(-i)) * ·) h

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole

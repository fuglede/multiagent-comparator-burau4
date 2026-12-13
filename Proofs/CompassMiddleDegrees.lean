import Proofs.CompassMiddleDeficit

/-! Fix both free exponent sums to zero to remove left and right translations. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {x y : F2}

def countB : F2 →* Multiplicative ℤ :=
  FreeGroup.lift fun d => Multiplicative.ofAdd (if d then (1:ℤ) else 0)

def indexB (x : F2) := Multiplicative.toAdd (countB x)
def closed (x : F2) := indexB x=0 ∧ indexB (exchange x)=0

theorem index_mul (x y : F2) : indexB (x*y)=indexB x+indexB y := by
  rw [indexB,map_mul,toAdd_mul]; rfl

theorem value_index (x : F2) : V x=powerB (indexB x) := by
  induction x using FreeGroup.induction_on with
  | one => simp [indexB,powerB]
  | of d =>
    cases d
    · change V axisGen=_
      simpa [indexB,countB,powerB,V_one] using (show V axisGen=1 by simpa using axis_value 1)
    simp [indexB,countB,powerB,crossGen]
  | inv_of d _ =>
    cases d
    · change V axisGen⁻¹=_
      simpa [indexB,countB,powerB,V_one] using (show V axisGen⁻¹=1 by simpa using axis_value (-1))
    simp [indexB,countB,powerB,crossGen]
  | mul x y a b =>
    rw [index_mul,V_mul,a,b,powerB,powerB,powerB,zpow_add,V_mul]

theorem index_zero : indexB x=0 ↔ V x=1 := by
  rw [value_index]
  constructor
  · intro h; rw [h,powerB,zpow_zero,V_one]
  intro t
  have v := (first_col (indexB x)).1
  rw [t,Matrix.one_apply_eq] at v
  nlinarith

theorem closed_of_kernel (h : rho (foldFree x)=1) : closed x := by
  have t (w : F2) (u : rho (foldFree w)=1) : indexB w=0 := by
    have e : X w=X 1 := rho_eq.mpr (by rw [u,map_one,map_one])
    apply index_zero.mpr
    rw [V,e,X_one,value_one]
  exact ⟨t x h,t _ ((Nielsen.reword_ker [.swapBasis] _).mpr h)⟩

theorem HasCode.closed_read {c : Code} (a : HasCode x c) (b : HasCode y c)
    (u : closed x) (v : closed y) : X x=X y := by
  obtain ⟨i,j,e⟩ := a.read b
  have z : i=0 := by
    have h : V x=V (crossGen^i*y*axisGen^j) := by rw [V,e]; rfl
    rw [index_zero.mp u.1,V_mul,axis_value,mul_one,V_mul,index_zero.mp v.1,mul_one] at h
    have t := (first_col i).1
    change 1=powerB i at h
    rw [← h,Matrix.one_apply_eq] at t
    nlinarith
  rw [z,zpow_zero,one_mul] at e
  have t := (closed_of_kernel (x:=x*(y*axisGen^j)⁻¹) (by
    rw [map_mul,map_inv,map_mul,map_inv,rho_eq.mp e,mul_inv_cancel])).2
  rw [map_mul,map_inv,map_mul,map_zpow,exchange_a,index_mul,u.2] at t
  have k : indexB (crossGen^j)=j := by simp [indexB,countB,crossGen]
  have r : indexB (exchange y*crossGen^j)=j := by rw [index_mul,v.2,k,zero_add]
  rw [show ∀ w, indexB w⁻¹= -indexB w by intro w; simp [indexB],r] at t
  simpa [show j=0 by omega] using e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle

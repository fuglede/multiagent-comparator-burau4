import Proofs.CompassVertexDirection

/-! Odd vertex indices preserve a parity distinction in the first surviving column. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix Seven

def OddIndex (u : F2) := u ∈ H ∧ ∃ k : ℤ, Index u (2*k+1)

def Distinct (A : Mat) := ∃ s p q : ℤ, s ≠ 0 ∧ A 1 0 = s*(2*p) ∧ A 2 0 = s*(2*q+1)

theorem Distinct.ne {A : Mat} (h : Distinct A) : A 1 0 + A 2 0 ≠ 0 := by
  obtain ⟨s,p,q,hs,hp,hq⟩ := h
  rw [hp,hq,← mul_add]
  exact mul_ne_zero hs (by omega)

theorem OddIndex.next {u : F2} {A : Mat} (h : OddIndex u) (b : Distinct A) :
    Distinct (D u * A - A * D u) := by
  obtain ⟨hu,k,hk⟩ := h
  have v := vertex_of_mem hu
  obtain ⟨m,n,e,p,q,r,t⟩ := v.data
  have he : -m+n = -(2*k+1) := T_inj (e.symm.trans hk)
  have he' : m = 2*k+1+n := by omega
  have e₀ : D u 0 0 = -(2*k+1) := by
    change mom 1 (X u 0 0) = _
    rw [e,mom_t,pow_one,he]
  have e₁ : D u 1 0 = 0 := by simp [D,slope,v.side.1]
  have e₂ : D u 2 0 = 0 := by simp [D,slope,v.side.2]
  obtain ⟨s,a,b,hs,ha,hb⟩ := b
  refine ⟨s,(4*k+2-8*n)*a - 6*n*(2*b+1),
    6*n*a + (8*n+2*k+1)*b + 4*n+k,hs,?_,?_⟩ <;>
    simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_three,e₀,e₁,e₂,p,q,r,t,ha,hb,he'] <;>
    ring

theorem color_odd (d : Bool) : OddIndex (color d) := ⟨color_mem d,0,index_color d⟩

theorem conjugate_odd {u v : F2} (h : OddIndex u) (a : v ∈ H) : OddIndex (v*u*v⁻¹) := by
  obtain ⟨hu,k,hk⟩ := h
  exact ⟨conjugate_mem a hu,k,hk.related hu ⟨v,a,rfl⟩⟩



theorem gen_bottom (j k : ℤ) :
    D (generator j k) 2 0 = k*j*(j-1)*(4*j+1) := by
  have hc : powerB (-j) 2 1 = (1-j) * ((1-j)-1) := by
    have e : powerB (1-j) = powerB (-j) * L := by
      rw [powerB,show 1-j = -j+1 by omega,zpow_add_one,V_mul,cross_V.1]; rfl
    have h := (first_col (1-j)).2.2
    rw [e] at h
    simpa [L,Matrix.mul_apply,Fin.sum_univ_three] using h
  obtain ⟨a,b,c⟩ := first_col j
  rw [gen_slope]
  change (powerB (-j) * J0 k * powerB j) 2 0 = _
  simp [J0,Matrix.mul_apply,Fin.sum_univ_three,a,b,c,hc,(first_col (-j)).2.2]
  ring

theorem gen_distinct {j k : ℤ} (hj : j ≠ 0) (hh : j ≠ 1) (hk : k ≠ 0) :
    Distinct (D (generator j k)) := by
  refine ⟨k*j*(j-1),-2*(j+1),2*j,mul_ne_zero (mul_ne_zero hk hj) (sub_ne_zero.mpr hh),?_,?_⟩
  · linear_combination gen_projection j k - gen_bottom j k
  · rw [gen_bottom]; ring
end
end Burau4.Compass.Signal.Band.Spectrum

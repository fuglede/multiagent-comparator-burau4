import Proofs.CompassVertexCriterion
import Proofs.Heisenberg

/-! The peripheral commutator is primitive in its cyclic centralizer. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


private theorem power_x (p : Heisenberg) (n : ℤ) : (p^n).x = n*p.x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one,Heisenberg.mul_x,ih]; ring
  | pred k ih => rw [zpow_sub_one,Heisenberg.mul_x,Heisenberg.inv_x,ih]; ring

private theorem area_power (p : Heisenberg) (hp : p.x=0) (n : ℤ) :
    (p^n).area = n*p.area := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => simp only [zpow_add_one,Heisenberg.mul_area,ih,power_x,hp]; ring
  | pred k ih =>
    rw [zpow_sub_one,Heisenberg.mul_area,Heisenberg.inv_area,ih,power_x,hp]
    ring

private theorem unit_root {r : F2} {m : ℤ} (h : loop = r^m) : m=1 ∨ m= -1 := by
  have hm : m ≠ 0 := by
    intro hz
    exact index_loop.nz (by decide) (by rw [h,hz,zpow_zero])
  have he : heisenbergQuotient loop = ⟨0,0,-1⟩ := by
    simp [loop,color,generator,axisGen,crossGen,heisenbergQuotient,Heisenberg.step]
    rfl
  rw [h,map_zpow] at he
  have hx := congrArg Heisenberg.x he
  rw [power_x] at hx
  have ha := congrArg Heisenberg.area he
  rw [area_power _ ((mul_eq_zero.mp hx).resolve_left hm)] at ha
  change _ = -1 at ha
  exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨_,by rw [mul_neg,ha,neg_neg]⟩)

theorem free_centralizer {x : F2} : Commute loop x ↔ x ∈ Subgroup.zpowers loop := by
  constructor
  · intro h
    obtain ⟨r,m,n,hm,hn⟩ := IsFreeGroup.commute_iff_exists_zpow.mp h
    rcases unit_root hm with h|h
    · exact ⟨n,by simp [hm,hn,h]⟩
    · exact ⟨-n,by simp [hm,hn,h]⟩
  · rintro ⟨k,rfl⟩
    exact (Commute.refl loop).zpow_right k

end
end Burau4.Compass.Signal.Band.Spectrum

import Proofs.CompassIncidenceForce

/-! Two mutually cancelling exponents on arbitrary levels, with vertex factors at both ends. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


theorem no_reflection {i k : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0) :
    ¬ accepts (vec (generator i k*generator (1-i) (-k))) := by
  intro ha
  have hm := reflected_gap hi ho hk ha
  rw [accepts_iff] at ha
  rcases lt_or_ge i 0 with e|e
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -(n:ℤ) := ⟨(-i).toNat,by omega⟩
    rw [Col.reflected_left] at ha
    apply Col.incompatible (by omega : 0 < n) hm _ ha
    intro d h
    exact reflected_slope hi ho hk (d := d) (by rwa [Col.reflected_left])
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = (n:ℤ)+1 := ⟨(i-1).toNat,by omega⟩
    rw [Col.reflected_right,reach_mirror] at ha
    apply Col.incompatible (by omega : 0 < n) (by omega : (-k)%4 = 2) _ ha
    intro d h
    have := reflected_slope hi ho hk (d := -d-1) (by rw [Col.reflected_right]; exact h.flip)
    omega

theorem opposite {i j k : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0) :
    accepts (vec (generator i k*generator j (-k))) ↔ j = i := by
  constructor
  · intro ha
    have e : passes (bridge i j k (-k) 0 0) := by
      apply bridge_test (u := 1) (by exact correct_one)
      rwa [mul_one]
    exact (pairing hk e).resolve_right (fun h => no_reflection hi ho hk (h ▸ ha))
  · rintro rfl
    have he : generator j k*generator j (-k) = 1 := by
      simp only [generator,zpow_neg]
      group
    rw [he,accepts_iff]
    exact .start (hit_mem H.one_mem)

theorem two_powers {u v : F2} (hu : u ∈ H) (hv : v ∈ H) {i j k : ℤ}
    (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0) :
    accepts (vec (u*(generator i k*generator j (-k))*v)) ↔ j = i := by
  rw [accepts_both hu hv,opposite hi ho hk]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence

import Statement

namespace Burau4

/-- A nonidentity element of the kernel is equivalent to failure of faithfulness. -/
theorem not_faithful_iff_exists_kernel_element :
    ¬ Faithful ↔ ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  classical
  constructor
  · intro h
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp h
    exact ⟨a * b⁻¹, fun he => hne (mul_inv_eq_one.mp he), by simp [hab]⟩
  · rintro ⟨b, hb, hr⟩ hinj
    exact hb (hinj (hr.trans rho.map_one.symm))

end Burau4

import Statement

namespace Challenge

/-- The four-strand reduced Burau representation is faithful over
`ℤ[t, t⁻¹]`. -/
theorem faithful : Function.Injective Burau4.rho := by
  sorry

/-- The four-strand reduced Burau representation has a nonidentity braid in
its kernel over `ℤ[t, t⁻¹]`. -/
theorem unfaithful : ∃ b : Burau4.Braid, b ≠ 1 ∧ Burau4.rho b = 1 := by
  sorry

end Challenge

import Proofs.CubeTests

/-! The two exponent sums and the four pairs of pivot exponents
detect precisely the abelianization of the mod-three cover. -/
namespace Burau4.ThreeCover

private theorem independence (n : Fin 10 → ℤ)
    (h : ∀ i, ∑ j, n j * columns j i = 0) : ∀ i, n i = 0 := by
  intro i
  have e0 := h 0
  have e1 := h 1
  have e2 := h 2
  have e3 := h 3
  have e4 := h 4
  have e5 := h 5
  have e6 := h 6
  have e7 := h 7
  have e8 := h 8
  have e9 := h 9
  norm_num [Fin.sum_univ_succ,columns] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  suffices 9 * n i = 0 by omega
  fin_cases i
  · change 9 * n 0 = 0
    linear_combination e0 - e2 + e3 + e6 - e7 + 2 * e8 + e9
  · change 9 * n 1 = 0
    linear_combination e1 - e4 + e5 - e6 + e7 - e8 + e9
  · change 9 * n 2 = 0
    linear_combination e1 - e4 - 2 * e5 - e6 - 2 * e7 - e8 - 2 * e9
  · change 9 * n 3 = 0
    linear_combination e1 + 2 * e4 + e5 + 2 * e6 + e7 + 2 * e8 + e9
  · change 9 * n 4 = 0
    linear_combination e0 - e2 - 2 * e3 - 2 * e6 - e7 + 2 * e8 + e9
  · change 9 * n 5 = 0
    linear_combination e0 - e2 - 2 * e3 + e6 - e7 - e8 + e9
  · change 9 * n 6 = 0
    linear_combination e0 - e2 - 2 * e3 + e6 + 2 * e7 - e8 - 2 * e9
  · change 9 * n 7 = 0
    linear_combination e0 + 2 * e2 + e3 + e6 - e7 - e8 - 2 * e9
  · change 9 * n 8 = 0
    linear_combination e0 + 2 * e2 + e3 + e6 + 2 * e7 + 2 * e8 + e9
  · change 9 * n 9 = 0
    linear_combination e0 + 2 * e2 + e3 - 2 * e6 - e7 - e8 + e9

theorem coordinate_kernel : coordinates.ker = commutator cover := by
  apply EvenFold.ker_eq_commutator_of_zpow basis generates
  intro n h
  apply independence
  intro i
  have e := congrArg (fun p : Multiplicative (Fin 10 → ℤ) => p.toAdd i) h
  simpa [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul,coordinate_basis] using e

/-- An integral Burau kernel word lifts to a null-homologous loop
in the nine-sheeted abelian cover of the folding rose. -/
theorem mem_commutator_of_rho_eq_one {w : FreeGroup Bool} (h : rho (foldFree w) = 1) :
    w ∈ ⁅cover,cover⁆ := by
  let x : cover := ⟨w,mem_of_endpoint (endpoint_zero h)⟩
  have hx : x ∈ commutator cover := by
    rw [← coordinate_kernel,MonoidHom.mem_ker]
    exact coordinates_one x h
  rw [← Subgroup.map_subtype_commutator]
  exact ⟨x,hx,rfl⟩

end Burau4.ThreeCover

import Proofs.QuaternionTranslation

/-! The two lifts of a parity generator give opposite translations.
Together with the parity coordinates this recovers all nine multiplicities. -/
namespace Burau4.QuaternionCover

private def components : V →* Multiplicative (Fin 4 → ℤ) where
  toFun p := Multiplicative.ofAdd
    ![p.toAdd.1.re,p.toAdd.1.im,p.toAdd.2.re,p.toAdd.2.im]
  map_one' := by apply Multiplicative.toAdd.injective; funext i; fin_cases i <;> rfl
  map_mul' x y := by apply Multiplicative.toAdd.injective; funext i; fin_cases i <;> rfl

private abbrev Z (k : ℕ) := Multiplicative (Fin k → ℤ)

noncomputable def joint : cover →* Z 5 × Z 4 :=
  (EvenFold.coordinates.comp includeEven).prod (components.comp vector)

private def old (j : Fin 9) := (lifts (fun i => Multiplicative.ofAdd (EvenFold.columns i)) j).toAdd
private def extra (j : Fin 9) := (components (vectors j)).toAdd

private theorem basis_joint (j : Fin 9) :
    joint (basis j) = (Multiplicative.ofAdd (old j),Multiplicative.ofAdd (extra j)) := by
  have he : EvenFold.coordinates ∘ EvenFold.evenGen =
      fun i => Multiplicative.ofAdd (EvenFold.columns i) := funext EvenFold.coordinate_gen
  change (EvenFold.coordinates (includeEven (basis j)),components (vector (basis j))) = _
  rw [include_basis,map_lifts,he,vector_basis]
  rfl

private theorem difference {n : Fin 9 → ℤ}
    (h : ∀ i, ∑ j, n j * extra j i = 0) :
    n 1 = n 2 ∧ n 3 = n 4 ∧ n 5 = n 6 ∧ n 7 = n 8 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  norm_num [Fin.sum_univ_succ,extra,components,vectors] at h₀ h₁ h₂ h₃
  simp only [show (2 : Gaussian).re = 2 from rfl,show (2 : Gaussian).im = 0 from rfl] at h₀ h₁
  omega

private theorem independent {n : Fin 9 → ℤ}
    (ha : ∀ i, ∑ j, n j * old j i = 0)
    (hb : ∀ i, ∑ j, n j * extra j i = 0) : ∀ j, n j = 0 := by
  obtain ⟨d₁,d₂,d₃,d₄⟩ := difference hb
  have h₀ := ha 0
  have h₁ := ha 1
  have h₂ := ha 2
  have h₃ := ha 3
  have h₄ := ha 4
  norm_num [Fin.sum_univ_succ,old,lifts,EvenFold.columns,d₁,d₂,d₃,d₄] at h₀ h₁ h₂ h₃ h₄
  have hz : n 0 = 0 ∧ n 2 = 0 ∧ n 4 = 0 ∧ n 6 = 0 ∧ n 8 = 0 := by omega
  intro j
  fin_cases j <;> simp [d₁,d₂,d₃,d₄,hz]

theorem joint_ker : joint.ker = commutator cover := by
  apply EvenFold.ker_eq_commutator_of_zpow basis generates
  intro n h
  apply independent
  · intro i
    have he := congrArg (MonoidHom.fst (Z 5) (Z 4)) h
    simp only [map_prod,map_zpow,map_one,basis_joint] at he
    have e := congrArg (fun p : Z 5 => p.toAdd i) he
    simpa [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul] using e
  · intro i
    have he := congrArg (MonoidHom.snd (Z 5) (Z 4)) h
    simp only [map_prod,map_zpow,map_one,basis_joint] at he
    have e := congrArg (fun p : Z 4 => p.toAdd i) he
    simpa [Finset.sum_apply,Pi.smul_apply,zsmul_eq_mul] using e

end Burau4.QuaternionCover

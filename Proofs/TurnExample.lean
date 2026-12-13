import Proofs.TurnWindow

/-! Calibration of the two integer tests. An exact evaluation modulo seven
at t = 3 detects a reduced path that passes both of them. -/
namespace Burau4.TurnCollection
open TurnDegrees NormalizedReflectionFrame LaurentPolynomial

private def eight : List (List ℤ) := [[0],[0],[1],[1],[0],[0],[1],[1]]
private def nine := eight ++ [[0,1]]

/-- Even all slopes at both ends and all cuts can fail to detect a
nonidentity product. Here the height suffices. -/
theorem ties_insufficient :
    ∃ l, Reduced l ∧ l.length = 8 ∧ ForcedTies l ∧ matrixPath l ≠ 1 := by
  refine ⟨eight,by simp [eight,Reduced],rfl,(allTied_iff _).mp (by decide),?_⟩
  intro e
  have := height_eq e 0
  revert this
  decide

private abbrev K := ZMod 7
private abbrev Mat := Matrix (Fin 3) (Fin 3) K
private def param : Kˣ := ⟨3,5,by decide,by decide⟩
private noncomputable def ev : R →+* K := eval₂ (Int.castRingHom K) param
private noncomputable def atThree (X : Mˣ) : Mat := X.val.map ev
private theorem at_mul (X Y : Mˣ) : atThree (X*Y) = atThree X * atThree Y := by
  simp [atThree,Matrix.map_mul]
private theorem at_one : atThree 1 = 1 := by simp [atThree]

private def D : Mat := !![2,0,0;0,4,0;0,0,1]
private def I : Mat := !![4,0,0;0,2,0;0,0,1]
private def B : Mat := !![1,0,0;0,0,3;0,5,0]
private def C : Mat := !![1,0,0;0,0,5;0,3,0]
private def P : Mat := !![0,1,0;1,0,0;0,0,1]

private theorem at_E : atThree E = B := by
  rw [atThree,E_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B,ev,LaurentNorm.s,t,eval₂_T,param] <;> decide

private theorem at_A : atThree A = D := by
  rw [atThree,A,folded,FreeGroup.lift_apply_of]
  change (Matrix.diagonal ![-T (-1),-t,1]).map ev = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,ev,t,eval₂_T,param] <;> decide

private theorem at_C : atThree (atom 1) = C := by
  have hi : atThree A⁻¹ = I := by
    have e : D * atThree A⁻¹ = 1 := by rw [← at_A,← at_mul,mul_inv_cancel,at_one]
    have h : I * D = 1 := by decide
    rw [← one_mul (atThree A⁻¹),← h,mul_assoc,e,mul_one]
  rw [atom,zpow_one,zpow_neg_one,at_mul,at_mul,at_A,at_E,hi]
  decide

private theorem at_P : atThree swap = P := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atThree,hs,P]

private theorem at_nine : atThree (matrixPath nine) = !![0,0,5;0,4,0;6,0,0] := by
  have h : atThree (atom 0) = B := by simpa [atom] using at_E
  simp only [matrixPath,nine,eight,List.cons_append,List.nil_append,List.map_cons,List.map_nil,
    List.prod_nil,List.prod_cons,mul_one,at_mul,at_C,h,at_P]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem admissible_insufficient :
    ∃ l, Reduced l ∧ l.length = 18 ∧ admissible l = true ∧ matrixPath l ≠ 1 := by
  refine ⟨nine ++ nine,by simp [Reduced,nine,eight],rfl,by decide,?_⟩
  intro e
  have h : matrixPath nine * matrixPath nine = 1 := by simpa [matrixPath] using e
  have he := congrArg atThree h
  rw [at_mul,at_nine,at_one] at he
  revert he
  decide

private def rotatedNine : List (List ℤ) := [[1],[0],[0],[1],[1],[0,1],[0],[0],[1]]

/-- All three predicted leading coefficients vanish. The next ones
certify nonidentity even though the original interval and height tests pass. -/
theorem second_detects :
    ∃ l, Reduced l ∧ admissible l = true ∧
      Windows.run l ⟨.mono 0,.mono 0,.mono 0⟩ = ⟨⟨21,0,2⟩,⟨23,0,2⟩,⟨22,0,-2⟩⟩ ∧
      matrixPath l ≠ 1 := by
  refine ⟨rotatedNine ++ rotatedNine,by simp [Reduced,rotatedNine],by decide,
    by decide +kernel,?_⟩
  exact fun he => (by decide +kernel :
    Windows.check (rotatedNine ++ rotatedNine) 0 0 0 ≠ true) (Windows.check_of_identity he 0 0 0)

private def five : List (List ℤ) := [[0],[0],[1],[0],[0,1]]

/-- A full pass on (1,1,1) loses both coefficients. Halfway around the
circuit, the forward and backward windows still disagree at degree six. -/
theorem split_detects :
    ∃ l, Reduced l ∧ l.length = 10 ∧ admissible l = true ∧ Windows.check l 0 0 0 = true ∧
      Windows.allSplits l = false ∧ matrixPath l ≠ 1 := by
  refine ⟨five ++ five,by simp [Reduced,five],rfl,by decide,by decide +kernel,?_,?_⟩
  · decide +kernel
  · exact fun he => (by decide +kernel : Windows.compareSplit five five 0 0 0 ≠ true)
      (Windows.compare_of_identity he 0 0 0)

end Burau4.TurnCollection

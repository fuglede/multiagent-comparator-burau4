import Proofs.CompassStates

/-! A four-state calculation gives the first possible coefficient of
the corner after any tiling. The final block supplies the initial state. -/
namespace Burau4.Compass
open Matrix Polynomial
noncomputable section

def seed : Fin 4 → Fin 4 := ![1,1,3,2]

theorem seed_col (i : Fin 4) :
    (headM i).col 0 = rail *ᵥ vec (seed i) ∨ (headM i).col 0 = -(rail *ᵥ vec (seed i)) := by
  fin_cases i <;> decide

theorem corner_factor {l : List Bool} {A : Plane} {k : ℕ} (ht : Realizes l k A) (n : ℕ) :
    ∃ B, const B * rail = rail * A ∧
      pencil (l ++ block n) 0 0 = X ^ k * (B * run n) 0 0 := by
  obtain ⟨B,hB,hA⟩ := ht
  have he : pencil (l ++ block n) * base = (X ^ k : ℤ[X]) • (base * (B * run n)) := by
    rw [pencil_append,mul_assoc,run_eq,← mul_assoc,hB,smul_mul_assoc,mul_assoc]
  refine ⟨B,hA,?_⟩
  simpa [base] using congrArg (fun Z : PM => Z 0 0) he

theorem lower_zero (b : List Tile) (n j : ℕ) (h : j < drops b) :
    (pencil (encodeTiles b ++ block n) 0 0).coeff j = 0 := by
  obtain ⟨B,_,he⟩ := corner_factor (realizes_tiles b) n
  rw [he,coeff_X_pow_mul',ite_eq_right (not_le_of_gt h)]

theorem corner_coeff (b : List Tile) (n : ℕ) :
    let a := (pencil (encodeTiles b ++ block n) 0 0).coeff (drops b)
    let v := vec (scan b (seed (kind n))) 0
    a = v ∨ a = -v := by
  dsimp only
  obtain ⟨B,hA,he⟩ := corner_factor (realizes_tiles b) n
  rw [he,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,← const_apply,map_mul,(run_data n).1]
  change (const B *ᵥ (headM (kind n)).col 0) 0 = _ ∨ (const B *ᵥ (headM (kind n)).col 0) 0 = _
  have hx : const B *ᵥ (rail *ᵥ vec (seed (kind n))) =
      rail *ᵥ (result b *ᵥ vec (seed (kind n))) := by rw [mulVec_mulVec,hA,mulVec_mulVec]
  have hr (v : Fin 2 → ℤ) : (rail *ᵥ v) 0 = v 0 := by simp [rail,mulVec,dotProduct]
  rcases seed_col (kind n) with h|h <;> rcases scan_vec b (seed (kind n)) with g|g <;>
    simp [h,mulVec_neg,hx,g,hr]

def detects (b : List Tile) (n : ℕ) : Prop :=
  scan b (seed (kind n)) = 1 ∨ scan b (seed (kind n)) = 2

theorem detects_iff (b : List Tile) (n : ℕ) :
    detects b n ↔ (pencil (encodeTiles b ++ block n) 0 0).coeff (drops b) ≠ 0 := by
  have hv (i : Fin 4) : vec i 0 ≠ 0 ↔ i = 1 ∨ i = 2 := by fin_cases i <;> decide
  unfold detects
  rw [← hv]
  rcases corner_coeff b n with h|h <;> simp only [h,neg_ne_zero]

theorem detected {b : List Tile} {n : ℕ} (h : detects b n) :
    pencil (encodeTiles b ++ block n) 0 0 ≠ 0 := by
  intro he
  exact (detects_iff b n).mp h (by rw [he,coeff_zero])

end
end Burau4.Compass

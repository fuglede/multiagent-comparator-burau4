import Proofs.CompassFilter

/-! The integer plane products can be tested by reading tiles from
right to left. The four states represent zero and three lines. -/
namespace Burau4.Compass
open Matrix
noncomputable section

def vec : Fin 4 → Fin 2 → ℤ := ![![0,0],![1,0],![1,1],![0,1]]

def singles : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,2,2,0],![0,1,1,0],![0,3,3,0],![0,2,2,0]]

def doubles : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,0,2,2],![0,2,3,1],![0,1,2,3],![0,3,1,2]]

def advance : Tile → Fin 4 → Fin 4
  | .one n => singles (kind n)
  | .two n _ => doubles (kind n)

def scan (b : List Tile) (i : Fin 4) := b.foldr advance i

theorem advance_vec (t : Tile) (i : Fin 4) :
    small t *ᵥ vec i = vec (advance t i) ∨ small t *ᵥ vec i = -vec (advance t i) := by
  cases t with
  | one n => simp only [small,advance]; generalize kind n = j; fin_cases j <;> fin_cases i <;> decide
  | two n k => simp only [small,advance]; generalize kind n = j; fin_cases j <;> fin_cases i <;> decide

theorem scan_vec (b : List Tile) (i : Fin 4) :
    result b *ᵥ vec i = vec (scan b i) ∨ result b *ᵥ vec i = -vec (scan b i) := by
  induction b with
  | nil => simp [result,scan]
  | cons t b ih =>
    rw [show result (t::b) = small t * result b from rfl,← mulVec_mulVec,
        show scan (t::b) i = advance t (scan b i) from rfl]
    rcases ih with h|h <;> rcases advance_vec t (scan b i) with e|e <;> simp [h,e,mulVec_neg]

theorem scan_zero (b : List Tile) (i : Fin 4) :
    result b *ᵥ vec i = 0 ↔ scan b i = 0 := by
  have he (k : Fin 4) : vec k = 0 ↔ k = 0 := by fin_cases k <;> decide
  rcases scan_vec b i with h|h <;> simp [h,he]

theorem result_zero_iff (b : List Tile) :
    result b = 0 ↔ scan b 1 = 0 ∧ scan b 3 = 0 := by
  rw [← scan_zero,← scan_zero]
  constructor
  · intro h; simp [h]
  · rintro ⟨h,g⟩
    apply Matrix.ext
    intro i j
    fin_cases j
    · simpa [vec,mulVec,dotProduct] using congrFun h i
    · simpa [vec,mulVec,dotProduct] using congrFun g i

theorem double_scan (b : List Tile) :
    result b ^ 2 = 0 ↔ scan b (scan b 1) = 0 ∧ scan b (scan b 3) = 0 := by
  simpa [result,scan,pow_two] using result_zero_iff (b++b)

end
end Burau4.Compass

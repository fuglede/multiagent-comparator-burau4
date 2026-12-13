import Proofs.CompassIntervals

/-! Detect arbitrary positive runs of Q separated by at least two P's.
A second family allows an arbitrary product of invertible pairs. -/
namespace Burau4.Compass
open Matrix
noncomputable section

def pack (m n : ℕ) : List Tile :=
  List.replicate m (.one 0) ++
    if n%3 = 2 then [.two 0 (n/3)] else [.one 0,.one n]

theorem pack_bits (m n : ℕ) :
    encodeTiles (pack m n) = List.replicate (m+2) true ++ List.replicate n false := by
  induction m with
  | zero =>
    unfold pack
    split
    · have he : 3*(n/3)+2 = n := by omega
      simp [encodeTiles,bits,block,he,List.replicate_succ]
    · simp [encodeTiles,bits,block,List.replicate_succ]
  | succ m ih =>
    rw [show pack (m+1) n = .one 0 :: pack m n from rfl,
      show encodeTiles (.one 0 :: pack m n) = true :: encodeTiles (pack m n) from rfl,ih]
    simp [List.replicate_succ]

def axis : Fin 2 → ℤ := ![1,1]

theorem pack_axis (m n : ℕ) :
    result (pack m n) *ᵥ axis = axis ∨ result (pack m n) *ᵥ axis = -axis := by
  induction m with
  | zero =>
    unfold pack
    split
    · simp [result,small,show kind 0 = 0 by decide]
      decide
    · have h : kind n ≠ 2 := by
        unfold kind
        split_ifs <;> decide
      have hh (i : Fin 4) (hi : i ≠ 2) :
          (singleM 0 * singleM i) *ᵥ axis = axis ∨
            (singleM 0 * singleM i) *ᵥ axis = -axis := by
        fin_cases i <;> first | contradiction | decide
      simpa [result,small,show kind 0 = 0 by decide] using hh _ h
  | succ m ih =>
    have he : result (pack (m+1) n) = singleM 0 * result (pack m n) := rfl
    rw [he,← Matrix.mulVec_mulVec]
    have hn : singleM 0 *ᵥ axis = -axis := by decide
    rcases ih with h|h <;> simp [h,hn,Matrix.mulVec_neg]


def stretches (l : List (ℕ × ℕ)) : List Bool :=
  l.flatMap fun p => List.replicate (p.1+2) true ++ List.replicate p.2 false

def packed (l : List (ℕ × ℕ)) := l.flatMap fun p => pack p.1 p.2

theorem packed_eq (l : List (ℕ × ℕ)) : encodeTiles (packed l) = stretches l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [show packed (p::l) = pack p.1 p.2 ++ packed l from rfl,
      show encodeTiles (pack p.1 p.2 ++ packed l) =
        encodeTiles (pack p.1 p.2) ++ encodeTiles (packed l) from List.flatMap_append,
      pack_bits,ih]
    rfl

theorem packed_axis (l : List (ℕ × ℕ)) :
    result (packed l) *ᵥ axis = axis ∨ result (packed l) *ᵥ axis = -axis := by
  induction l with
  | nil => simp [result,packed]
  | cons p l ih =>
    have he : result (packed (p::l)) = result (pack p.1 p.2) * result (packed l) := by
      simp [result,packed]
    rw [he,← Matrix.mulVec_mulVec]
    rcases ih with h|h <;> rcases pack_axis p.1 p.2 with he|he <;>
      simp [h,he,Matrix.mulVec_neg]

theorem no_stretches (l : List (ℕ × ℕ)) : ¬ Square (stretches l) := by
  rw [← packed_eq]
  intro h
  have hh := tiles_zero _ h.closed h.nonempty h.eq
  have hz : (result (packed l) ^ 2) *ᵥ axis = axis := by
    rw [pow_two,← Matrix.mulVec_mulVec]
    rcases packed_axis l with he|he <;> simp [he,Matrix.mulVec_neg]
  rw [hh,Matrix.zero_mulVec] at hz
  exact (by decide : (0 : Fin 2 → ℤ) ≠ axis) hz


def pairs (l : List (ℕ × ℕ)) := l.map fun p => Tile.two (p.1+1) p.2

theorem pairs_det (l : List (ℕ × ℕ)) : (result (pairs l)).det = 1 := by
  induction l with
  | nil => simp [result,pairs]
  | cons p l ih =>
    have he : result (pairs (p::l)) = pairM (kind (p.1+1)) * result (pairs l) := rfl
    rw [he,det_mul,ih,mul_one]
    unfold kind
    simp only [Nat.succ_ne_zero,ite_false]
    split_ifs <;> decide

theorem no_pairs (l : List (ℕ × ℕ)) : ¬ Square (encodeTiles (pairs l)) := by
  intro h
  have hh := congrArg Matrix.det (tiles_zero _ h.closed h.nonempty h.eq)
  simp [Matrix.det_pow,pairs_det] at hh

end
end Burau4.Compass

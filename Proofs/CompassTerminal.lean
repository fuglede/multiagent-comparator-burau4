import Proofs.CompassPatterns

/-! The terminal pair PPQⁿ supplies the same line for every n,
including the case n = 2 modulo three where it loses a power of X. -/
namespace Burau4.Compass
open Matrix Polynomial
noncomputable section

def Seeded (b : List Tile) : Prop :=
  ∃ B, pencil (encodeTiles b) * base = (X ^ drops b : ℤ[X]) • (base * B) ∧
    ((const B).col 0 = rail *ᵥ axis ∨ (const B).col 0 = -(rail *ᵥ axis))

theorem Seeded.prepend {r : List Tile} (hr : Seeded r) (b : List Tile)
    (h : result b *ᵥ axis = axis ∨ result b *ᵥ axis = -axis) : Seeded (b ++ r) := by
  obtain ⟨B,hB,hA⟩ := realizes_tiles b
  obtain ⟨D,hD,hv⟩ := hr
  refine ⟨B*D,?_,?_⟩
  · rw [show encodeTiles (b++r) = encodeTiles b ++ encodeTiles r from List.flatMap_append,
        show drops (b++r) = drops b + drops r by simp [drops],pencil_append,mul_assoc,hD,
        mul_smul_comm,← mul_assoc,hB,smul_mul_assoc,mul_assoc,← mul_smul,← pow_add,add_comm]
  · have he : (const (B*D)).col 0 = const B *ᵥ (const D).col 0 := by rw [map_mul]; rfl
    have hh : const B *ᵥ (rail *ᵥ axis) = rail *ᵥ (result b *ᵥ axis) := by
      rw [mulVec_mulVec,hA,mulVec_mulVec]
    rw [he]
    rcases h with g|g <;> rcases hv with e|e <;> simp [e,hh,g,mulVec_neg]

theorem terminal_pair (k : ℕ) : Seeded [.two 0 k] := by
  have hm : kind (3*k+2) = 2 := by simp [kind,Nat.add_mod]
  obtain ⟨B,hB,_⟩ := pair_factor 0 _ hm
  obtain ⟨hn,hl,_⟩ := run_data 0
  obtain ⟨hk,_,he⟩ := run_data (3*k+2)
  have hc : const B = tailM 0 + headM 0 * nextTwo := by
    rw [← linear_X,← hB,linear_mul,hn,hk,hm,hl,he hm]
    rfl
  refine ⟨B,?_,?_⟩
  · simp only [encodeTiles,List.flatMap_cons,List.flatMap_nil,List.append_nil,bits,
      drops,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,loss]
    rw [pencil_append,mul_assoc,run_eq,← mul_assoc,run_eq,mul_assoc,hB,mul_smul_comm,pow_one]
  · rw [hc]; decide

theorem terminal_single (n : ℕ) (h : n % 3 ≠ 2) : Seeded [.one 0,.one n] := by
  have hn : kind n ≠ 2 := by unfold kind; split_ifs <;> decide
  refine ⟨run 0 * run n,?_,?_⟩
  · simp [encodeTiles,bits,drops,loss,pencil_append,mul_assoc,run_eq,← mul_assoc (pencil (block 0))]
  · rw [map_mul,(run_data 0).1,(run_data n).1]
    generalize kind n = j at hn ⊢
    fin_cases j <;> first | contradiction | decide

end
end Burau4.Compass

import Proofs.CompassSevenGaps

/-! Either generator can serve as the counted letter in the seven-turn argument. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame Heights Nielsen

variable {v w : List Bool}

theorem count_true (h : positive v = positive w) : v.count true = w.count true := by
  have he : product v.reverse = product w.reverse := by simp [product,h]
  have := pathM_length (signature.mp he).1
  simpa [indices_length] using this

theorem few_true (h : positive v = positive w) (hl : v.count true ≤ 7) : v = w := by
  have he : product v.reverse = product w.reverse := by simp [product,h]
  obtain ⟨hp,hr⟩ := signature.mp he
  have hh := pathM_seven hp (by simpa [indices_length] using hl)
  have he := recover_indices v.reverse 0
  rw [hh,hr,recover_indices] at he
  exact List.reverse_inj.mp he.symm

def encode : List Bool → F
  | [] => 1
  | true::w => FreeGroup.of true * encode w
  | false::w => (FreeGroup.of false)⁻¹ * encode w

theorem folded_encode (w : List Bool) : folded (encode w) = positive w := by
  induction w with
  | nil => exact map_one folded
  | cons d w ih =>
    cases d <;> simp [encode,positive_cons,ih,atom_true,atom_false]

def exchange : F →* F :=
  Move.invertFirst.substitute.comp (Move.swapBasis.substitute.comp Move.invertFirst.substitute)

theorem exchange_encode (w : List Bool) : exchange (encode w) = encode (flip w) := by
  induction w with
  | nil => exact map_one exchange
  | cons d w ih =>
    cases d <;> simp [encode,flip] at ih ⊢ <;> rw [ih] <;> simp [exchange,Move.image]

theorem exchange_iff (z : F) : folded (exchange z) = 1 ↔ folded z = 1 := by
  rw [← rho_eq_one_iff,← rho_eq_one_iff]
  exact reword_ker [.invertFirst,.swapBasis,.invertFirst] z

theorem flip_positive (h : positive v = positive w) : positive (flip v) = positive (flip w) := by
  have he := (exchange_iff (encode v * (encode w)⁻¹)).mpr
    (by rw [map_mul,map_inv,folded_encode,folded_encode,h,mul_inv_cancel])
  rwa [map_mul,map_inv,exchange_encode,exchange_encode,map_mul,map_inv,folded_encode,folded_encode,
    mul_inv_eq_one] at he

theorem minority (h : positive v = positive w) (hne : v ≠ w) (d : Bool) : 8 ≤ v.count d := by
  by_contra! hh
  cases d
  · have hf := few_true (flip_positive h) (by rw [(flip_counts _).2]; omega)
    apply hne
    simpa [flip,Function.comp_def] using congrArg flip hf
  · exact hne (few_true h (by omega))

end
end Burau4.Compass.Seven

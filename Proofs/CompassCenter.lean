import Proofs.CompassSymmetry

/-! A cyclic square forces a precise center of symmetry on the
polynomial of every complementary interval. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def link (r : List Bool) := bridge false false r

theorem Square.center {r : List Bool} {n : ℕ} (h : Square (List.replicate n true ++ r)) :
    (link r).natTrailingDegree + (link r).natDegree =
      2 * high (List.replicate n true ++ r) + 2 := by
  have he := h.deleted_order
  have ho := opposite_low r
  unfold low at he
  unfold link
  omega

theorem Square.reciprocal {r : List Bool} {n : ℕ} (h : Square (List.replicate n true ++ r)) :
    let k := 2 * high (List.replicate n true ++ r) + 2
    reflect k (link r) = link r := by
  have hh := h.center
  have hd := h.deleted
  rw [opposite_eq,reversed_shift (bridge_degree false false r),← mul_assoc,← pow_add] at hd
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero r.length (X_ne_zero (R := ℤ)))
  rw [reversed_shift (by omega : (link r).natDegree ≤ 2 * high (List.replicate n true ++ r)+2),
    ← mul_assoc,← pow_add]
  have hb : (link r).natDegree ≤ r.length + 2 := bridge_degree _ _ _
  rw [show r.length + (2 * high (List.replicate n true ++ r) + 2 - (link r).natDegree) =
    high (List.replicate n true ++ r) * 2 + (r.length+2 - (link r).natDegree) by omega]
  exact hd.symm

theorem Square.coeff_symm {r : List Bool} {n i j : ℕ}
    (h : Square (List.replicate n true ++ r))
    (hij : i+j = 2 * high (List.replicate n true ++ r) + 2) :
    (link r).coeff i = (link r).coeff j := by
  have he := congrArg (fun p : ℤ[X] => p.coeff i) h.reciprocal
  rw [coeff_reflect,revAt_le (by omega),← hij,Nat.add_sub_cancel_left] at he
  exact he.symm

def centerGap (r : List Bool) : ℕ :=
  (3*((link r).natTrailingDegree + (link r).natDegree) -
    (2*r.length + 2*r.count true + 6)) / 4

theorem Square.center_gap {r : List Bool} {n : ℕ} (h : Square (List.replicate n true ++ r)) :
    centerGap r = n := by
  have hc := h.closed
  have he := h.center
  simp [high,Closed] at he hc
  unfold centerGap
  omega

end
end Burau4.Compass

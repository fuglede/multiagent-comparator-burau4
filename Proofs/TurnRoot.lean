import Proofs.TurnCaps

/-! The two outer differences of a five-turn side are determined
by jets of its middle coordinate. -/
namespace Burau4.TurnCollection.Sides
open LaurentPolynomial
noncomputable section

def middle (a b c d e : ℤ) : R :=
  -P^3 + J * (P^2 * (P * T (a-e) - T (a-c) - T (c-e)) + J * T (a-e+(d-b)))

/-- Two jets recover the outer differences of a five-turn side
from its middle coordinate. -/
theorem extremes {a b c d e a' b' c' d' e' : ℤ}
    (h : middle a b c d e = middle a' b' c' d' e') :
    a-e = a'-e' ∧ d-b = d'-b' := by
  have hj : J ≠ 0 := by intro e; have := head_J.first; simp [e] at this
  have hp : P ≠ 0 := by intro e; have := head_P.first; simp [e] at this
  unfold middle at h
  have he := mul_left_cancel₀ hj (add_left_cancel h)
  let f (a b c d e : ℤ) : R := P*T (a-e) - T (a-c) - T (c-e) - T (a-e+(d-b))
  have hm : a-e+(d-b) = a'-e'+(d'-b') := by
    apply cube_jet (f := f a b c d e) (g := f a' b' c' d' e')
    unfold f
    unfold J at he
    linear_combination he
  rw [hm] at he
  have hn := mul_left_cancel₀ (pow_ne_zero 2 hp) (add_right_cancel he)
  have hw : a-e = a'-e' := first_jet_shape (by omega) (by omega) hn
  exact ⟨hw,by omega⟩

end
end Burau4.TurnCollection.Sides

import Proofs.CompassSevenPlane

/-! The cubic term of the six-turn coordinate has a definite sign on the remaining plane. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def cube (n : ℤ) := 27*n^3 + 162*n
def single (n : ℤ) := 3*n^3 + 6*n
def double (n : ℤ) := 9*n^3 + 36*n
def off (n : ℤ) := -8*n^3 - 36*n

def third (a b c d e f : ℤ) :=
  cube (a-f) + single (a-b) + single (e-f) + single (c-d) -
    double (a-d) - double (c-f) + off (a-b+(d-f)) + off (a-f+(e-c))

theorem m3_six (a b c d e f : ℤ) :
    mom 3 (stepSix a b c d e f) = third a b c d e f := by
  rw [six_eq,third]
  simp only [map_add,map_sub,j_mom,m3p3,m3p2,m3p1,cube,single,double,off]
  ring

def quad (x y k : ℤ) := 10*x^2 + 71*y^2 + 42*x*y + 42*k^2 - 20

theorem quad_pos (x y k : ℤ) (hk : k ≠ 0) : 0 < quad x y k := by
  have hh : 10*quad x y k = (10*x+21*y)^2 + 269*y^2 + 420*k^2 - 200 := by
    unfold quad
    ring
  have : 0 < k^2 := sq_pos_of_ne_zero hk
  have := sq_nonneg (10*x+21*y)
  have := sq_nonneg y
  omega

theorem third_delta (a b c d e f k : ℤ) (h₁ : 2*b+4*c+d-4*e-3*f+5*k = 0)
    (h₂ : -a+2*c-e+k = 0) :
    2 * (third (a-3*k) (b+3*k) (c-2*k) (d+3*k) (e-3*k) (f+k) - third a b c d e f) =
    9 * k * quad (2*e-2*c-k) (f-d-k) k := by
  rw [show a = 2*c-e+k by omega]
  unfold third cube single double off quad
  linear_combination k*(42*b-252*c+168*e+255*f-213*d-129*k)*h₁


theorem Shift.zero {r a b c d e f k : ℤ} (h : Shift r a b c d e f k) : k = 0 := by
  by_contra hk
  obtain ⟨_,h₁,h₂⟩ := h.plane hk
  have he := third_delta a b c d e f k h₁ h₂
  unfold Shift at h
  have hm := congrArg (mom 3) h.right
  rw [m3_six,m3_six] at hm
  rw [hm,sub_self,mul_zero] at he
  exact (mul_ne_zero (mul_ne_zero (by decide) hk) (quad_pos _ _ _ hk).ne') he.symm

theorem seven_injective {r a b c d e f r' a' b' c' d' e' f' : ℤ}
    (h : matrixPath (seven r a b c d e f) = matrixPath (seven r' a' b' c' d' e' f')) :
    r = r' ∧ a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
  have hh := read_matrix h
  obtain ⟨k,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hh.line
  have : k = 0 := Shift.zero hh
  omega
end
end Burau4.Compass.Seven

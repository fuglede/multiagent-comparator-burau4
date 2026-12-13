import Proofs.TurnDegrees

/-! A four-against-two comparison excludes Laurent hexagons of normalized
Burau turns. No bounds on the number or size of the internal powers. -/
namespace Burau4.TurnDegrees
open NormalizedReflectionFrame
noncomputable section

/-- A nonempty reduced product of conjugates, with the indices of its
two end factors and the two degrees of its diagonal entry. -/
structure Block where
  X : Mˣ
  i : ℤ
  j : ℤ
  H : ℤ
  L : ℤ
  plane : Plane X i j H L
  back : Plane X⁻¹ j i L H

theorem swap_inv : swap⁻¹ = swap := (mul_eq_one_iff_eq_inv'.mp swap_square).symm

theorem E_inv : E⁻¹ = E := by
  have he : swap * folded (FreeGroup.of true) * swap = (folded (FreeGroup.of true))⁻¹ := by
    rw [← folded_invert, invertGenerators, FreeGroup.lift_apply_of, map_inv]
  rw [E,mul_inv_rev,swap_inv,← he,mul_assoc _ swap swap,swap_square,mul_one]

theorem atom_inv (n : ℤ) : (atom n)⁻¹ = atom n := by
  simp [atom,mul_inv_rev,E_inv,mul_assoc]

def single (n : ℤ) : Block :=
  ⟨atom n,n,n,1,1,atom_plane n,by rw [atom_inv]; exact atom_plane n⟩

def join (a b : Block) (h : a.j ≠ b.i) : Block :=
  ⟨a.X*b.X, a.i,b.j,a.H+b.H+max 0 (a.j-b.i),a.L+b.L+max 0 (b.i-a.j),
    a.plane.join b.plane h,by
      rw [mul_inv_rev,add_comm a.L,add_comm a.H]
      exact b.back.join a.back h.symm⟩

def turn (a : Block) := a.X * swap

theorem turn_val (a : Block) :
    (turn a).val = !![0,1,0;a.X.val 1 1,0,a.X.val 1 2;a.X.val 2 1,0,a.X.val 2 2] := by
  rw [turn,Units.val_mul,a.plane.shape]
  change _ * !![0,1,0;1,0,0;0,0,1] = _
  simp

private theorem two_back (a b : Block) :
    ((turn a * turn b)⁻¹).val 0 0 = b.X⁻¹.val 1 1 := by
  simp only [turn,mul_inv_rev,swap_inv,Units.val_mul]
  conv_lhs => rw [a.back.shape,b.back.shape]
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  simp [hs]

theorem two_ne (a b : Block) : turn a * turn b ≠ 1 := by
  intro h
  have he := two_back a b
  rw [h,inv_one,Units.val_one,Matrix.one_apply_eq] at he
  have ht := b.back.d.hi
  rw [← he,ends_one.hi,WithBot.coe_inj] at ht
  exact b.plane.low.ne ht

theorem four_ne (a b c d : Block) : turn a * turn b * turn c * turn d ≠ 1 := by
  intro h
  rw [mul_assoc _ (turn c),mul_eq_one_iff_eq_inv] at h
  have he := congrArg (fun U : Mˣ => U.val 0 1) h
  simp only [turn, mul_inv_rev,swap_inv,Units.val_mul] at he
  rw [a.plane.shape,b.plane.shape,c.back.shape,d.back.shape] at he
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  simp [hs,-mul_eq_zero] at he
  have ht := (d.back.b.mul c.back.c).hi
  have hz : d.X⁻¹.val 1 2 * c.X⁻¹.val 2 1 = 0 := by simpa using he
  rw [hz] at ht
  rw [LaurentPolynomial.degree_zero] at ht
  exact WithBot.coe_ne_bot ht.symm

def width (a : Block) : ℤ := a.H + a.L

private theorem opposite_lt (a b c d e f : Block)
    (h : turn a * turn b * turn c * turn d * turn e * turn f = 1) :
    width c < width f := by
  rw [mul_assoc _ (turn e),mul_eq_one_iff_eq_inv] at h
  have he := congrArg (fun U : Mˣ => U.val 0 0) h
  change (turn a * turn b * turn c * turn d).val 0 0 = ((turn e * turn f)⁻¹).val 0 0 at he
  rw [two_back] at he
  simp [turn_val, Matrix.mul_apply, Fin.sum_univ_three] at he
  have hb := ((b.plane.b.mul c.plane.e).mul d.plane.c).bound f.back.d
    (b.plane.d.mul d.plane.d).neg (by rw [eq_add_neg_iff_add_eq,add_comm]; simpa using he)
  have := b.plane.high
  have := b.plane.low
  have := c.plane.high
  have := c.plane.low
  have := d.plane.high
  have := d.plane.low
  have := f.plane.high
  have := f.plane.low
  unfold width
  omega

/-- Comparing a four-turn prefix with the inverse of the remaining pair
forces a strict width inequality. Half a rotation reverses it. -/
theorem six_ne (a b c d e f : Block) :
    turn a * turn b * turn c * turn d * turn e * turn f ≠ 1 := by
  intro h
  apply (opposite_lt a b c d e f h).not_ge
  apply le_of_lt
  apply opposite_lt d e f a b c
  rw [mul_assoc _ (turn e),mul_assoc _ (turn d)] at h
  simpa only [mul_assoc] using mul_eq_one_comm.mp h

end
end Burau4.TurnDegrees

import Proofs.EvenFold
import Proofs.HalfTurnMoments
import Mathlib.GroupTheory.SemidirectProduct

/-! The parity cover detects one additional signed height moment. -/
namespace Burau4.HeightParityMoments

open scoped commutatorElement
open SemidirectProduct

private abbrev F := FreeGroup Bool
private abbrev T := Multiplicative ℤ
private abbrev Sign := Multiplicative (ZMod 2)
private abbrev a : F := FreeGroup.of false
private abbrev b : F := FreeGroup.of true

private def flip : Sign := Multiplicative.ofAdd 1

private theorem flip_ne_one : flip ≠ 1 := by decide
private theorem flip_mul : flip * flip = 1 := by decide

private theorem sign_cases (p : Sign) : p = 1 ∨ p = flip := by
  fin_cases p <;> decide

private def negate : MulAut T where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by simp [mul_comm]

private def action : Sign →* MulAut T where
  toFun p := if p = 1 then 1 else negate
  map_one' := by simp
  map_mul' p q := by
    rcases sign_cases p with rfl | rfl
    · simp
    rcases sign_cases q with rfl | rfl
    · simp
    rw [flip_mul]
    simp [flip_ne_one]
    ext x
    simp [negate]

private abbrev G := T ⋊[action] Sign
private abbrev trans : T →* G := inl
private abbrev refl : Sign →* G := inr

private def affine : F →* G :=
  FreeGroup.lift fun i => if i then refl flip else trans (Multiplicative.ofAdd 1)

private theorem affine_a : affine a = trans (Multiplicative.ofAdd 1) := FreeGroup.lift_apply_of
private theorem affine_b : affine b = refl flip := FreeGroup.lift_apply_of

private theorem even_right_one {w : F} (hw : w ∈ EvenFold.even) :
    (affine w).right = 1 := by
  have hle := EvenFold.even_le_ker_of_a_eq_one
    ((rightHom : G →* Sign).comp affine) (by simp [affine_a]) (by simp [affine_b, flip_mul])
  exact hle hw

private theorem affine_commutator_even :
    ⁅EvenFold.even, EvenFold.even⁆ ≤ affine.ker := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  change affine ⁅x,y⁆ = 1
  rw [map_commutatorElement]
  have hx' : affine x = trans (affine x).left := by
    nth_rw 1 [← inl_left_mul_inr_right (affine x), even_right_one hx, map_one, mul_one]
  have hy' : affine y = trans (affine y).left := by
    nth_rw 1 [← inl_left_mul_inr_right (affine y), even_right_one hy, map_one, mul_one]
  rw [hx', hy']
  exact ((Commute.all (affine x).left (affine y).left).map trans).commutator_eq

private theorem flip_power_eq_one (h : ℤ) : flip ^ h = 1 ↔ h % 2 = 0 := by
  change h • (1 : ZMod 2) = 0 ↔ h % 2 = 0
  rw [zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num

/-- The pivot exponent with a sign determined by its height parity. -/
def parityWeight (h m : ℤ) : ℤ := if h % 2 = 0 then m else -m

private theorem affine_pivot (h m : ℤ) :
    affine (OuterPairingJet.pivot h m) = trans (Multiplicative.ofAdd (parityWeight h m)) := by
  simp only [OuterPairingJet.pivot, map_mul, map_zpow, affine_a, affine_b]
  simp only [← map_zpow trans, ← map_zpow refl]
  have hm : ((Multiplicative.ofAdd (1 : ℤ)) ^ m : T) = Multiplicative.ofAdd m := by
    apply Multiplicative.toAdd.injective
    change m • (1 : ℤ) = m
    simp
  rw [hm, zpow_neg, ← inl_aut]
  change trans (action (flip ^ h) (Multiplicative.ofAdd m)) = _
  by_cases hh : h % 2 = 0
  · simp [action, parityWeight, hh, (flip_power_eq_one h).2 hh]
  · have hp : flip ^ h ≠ 1 := fun e => hh ((flip_power_eq_one h).1 e)
    simp [action, parityWeight, negate, hh, hp]

private theorem affine_pivots (labels : List (ℤ × ℤ)) :
    affine (labels.map fun p => OuterPairingJet.pivot p.1 p.2).prod =
      trans (Multiplicative.ofAdd ((labels.map fun p => parityWeight p.1 p.2).sum)) := by
  induction labels with
  | nil => simp
  | cons p tail ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [map_mul, affine_pivot, ih, ← map_mul]
    rfl

/-- In a height-zero integral folding kernel word, the even-height and
odd-height totals agree. Together with the zeroth moment, both are zero. -/
theorem parity_moment_of_kernel (labels : List (ℤ × ℤ))
    (h : rho (foldFree (OuterPairingJet.word labels 0)) = 1) :
    (labels.map fun p => parityWeight p.1 p.2).sum = 0 := by
  have ha : affine (OuterPairingJet.word labels 0) = 1 :=
    affine_commutator_even (EvenFold.mem_commutator_even_of_rho_eq_one h)
  have word_eq : OuterPairingJet.word labels 0 =
      (labels.map fun p => OuterPairingJet.pivot p.1 p.2).prod := by
    rw [OuterPairingJet.word, zpow_zero, mul_one]
  rw [word_eq, affine_pivots] at ha
  exact congrArg (fun x : G => x.left.toAdd) ha

/-- The total pivot exponent at heights with a prescribed parity. -/
def parityTotal (labels : List (ℤ × ℤ)) (r : ℤ) : ℤ :=
  (labels.map fun p => if p.1 % 2 = r then p.2 else 0).sum

private theorem splitParitySums (labels : List (ℤ × ℤ)) :
    HalfTurnMoments.rawMoment labels 0 = parityTotal labels 0 + parityTotal labels 1 ∧
    (labels.map fun p => parityWeight p.1 p.2).sum =
      parityTotal labels 0 - parityTotal labels 1 := by
  induction labels with
  | nil => simp [HalfTurnMoments.rawMoment, parityTotal]
  | cons p tail ih =>
    rcases ih with ⟨hadd, hsub⟩
    have hp : p.1 % 2 = 0 ∨ p.1 % 2 = 1 := by omega
    simp only [HalfTurnMoments.rawMoment, List.map_cons, List.sum_cons, pow_zero, mul_one]
      at hadd ⊢
    simp only [parityTotal, parityWeight, List.map_cons, List.sum_cons] at hadd hsub ⊢
    rcases hp with hp | hp <;>
      simp only [hp, one_ne_zero, zero_ne_one, ite_true, ite_false, zero_add] <;>
      omega

/-- Both parity classes have zero total pivot exponent in a height-zero
folding kernel word. -/
theorem parity_totals_of_kernel (labels : List (ℤ × ℤ))
    (h : rho (foldFree (OuterPairingJet.word labels 0)) = 1) :
    parityTotal labels 0 = 0 ∧ parityTotal labels 1 = 0 := by
  obtain ⟨hadd, hsub⟩ := splitParitySums labels
  have hsum := (HalfTurnMoments.raw_moments_of_kernel labels h).1
  have hsign := parity_moment_of_kernel labels h
  omega

end Burau4.HeightParityMoments

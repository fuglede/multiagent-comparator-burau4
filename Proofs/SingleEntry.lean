import Proofs.FoldKernel
import Proofs.FoldGenerators
import Proofs.Heisenberg
import Proofs.Reduction
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A single Laurent entry can trigger a kernel commutator. The scaled
Squier form also identifies the projective last-row stabilizer with the
matrix centralizer of the three-puncture twist. -/
namespace Burau4.SingleEntry

open Gen
open scoped commutatorElement

private noncomputable def adj (m : M) : M :=
  (m.map (LaurentPolynomial.invert (R := ℤ))).transpose

private theorem adj_mul (m n : M) : adj (m * n) = adj n * adj m := by
  simp [adj, Matrix.map_mul, Matrix.transpose_mul]

private theorem adj_one : adj 1 = 1 := by simp [adj]

/-- A scalar multiple of the Squier form. Its first row is the covector of
the rank-one reflection at the first Artin generator. -/
private noncomputable def form : M := !![-(1+t), 1, 0; t, -(1+t), 1; 0, t, -(1+t)]

private theorem gen_preserves (g : Gen) :
    adj (genMatrix g) * form * genMatrix g = form := by
  let u : R := LaurentPolynomial.T (-1)
  have hbar : LaurentPolynomial.invert t = u := by simp [t, u]
  have htu : t * u = 1 := by
    change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = (1 : R)
    rw [← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero
  cases g <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp only [adj, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.map_apply,
      genMatrix, form] <;> simp [hbar] <;> ring_nf <;>
    first | linear_combination htu | linear_combination -htu | linear_combination t*htu |
            linear_combination -t*htu | linear_combination (1+t)*htu | linear_combination -(1+t)*htu

private noncomputable def isometries : Subgroup Braid where
  carrier := {g | adj (rho g).val * form * (rho g).val = form}
  one_mem' := by simp [adj_one]
  mul_mem' {g h} hg hh := by
    change adj (rho g).val * form * (rho g).val = form at hg
    change adj (rho h).val * form * (rho h).val = form at hh
    change adj (rho (g*h)).val * form * (rho (g*h)).val = form
    simp only [map_mul, Units.val_mul, adj_mul]
    simpa only [Matrix.mul_assoc] using
      (show adj (rho h).val * (adj (rho g).val * form * (rho g).val) * (rho h).val = form by rw [hg, hh])
  inv_mem' {g} hg := by
    change adj (rho g).val * form * (rho g).val = form at hg
    change adj (rho g⁻¹).val * form * (rho g⁻¹).val = form
    rw [map_inv]
    nth_rw 1 [← hg]
    have hinv : adj (rho g)⁻¹.val * adj (rho g).val = 1 := by
      rw [← adj_mul, Units.mul_inv, adj_one]
    simp only [← Matrix.mul_assoc, hinv, one_mul]
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private theorem preserves_form (g : Braid) : adj (rho g).val * form * (rho g).val = form :=
  PresentedGroup.generated_by relators isometries (fun a => by
    change adj (rho (sigma a)).val * form * (rho (sigma a)).val = form
    rw [rho_sigma]
    exact gen_preserves a) g

/-- A first column lying in the two outer coordinate axes has Laurent norm one
for the sum of the two coordinate norms. -/
theorem first_column_norm_on_edge_plane (w : Braid)
    (hm : (rho w).val 1 0 = 0) :
    (rho w).val 0 0 * LaurentPolynomial.invert ((rho w).val 0 0) +
      (rho w).val 2 0 * LaurentPolynomial.invert ((rho w).val 2 0) = 1 := by
  let X := (rho w).val
  have hm' : X 1 0 = 0 := hm
  have e := congrArg (fun M : M => M 0 0) (preserves_form w)
  change (adj X * form * X) 0 0 = form 0 0 at e
  simp [Matrix.mul_apply, Fin.sum_univ_three, adj, form, hm'] at e
  have hnz : -(1+t : R) ≠ 0 := by
    intro h
    have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
    simp [t, LaurentPolynomial.eval₂_T] at h'
  apply mul_left_cancel₀ hnz
  change -(1+t) * (X 0 0 * LaurentPolynomial.invert (X 0 0) +
    X 2 0 * LaurentPolynomial.invert (X 2 0)) = -(1+t) * 1
  linear_combination e

private theorem form_inverse (x : Braid) :
    form * (rho x)⁻¹.val = adj (rho x).val * form := by
  calc
    _ = (adj (rho x).val * form * (rho x).val) * (rho x)⁻¹.val :=
      congrArg (fun Y : M => Y * (rho x)⁻¹.val) (preserves_form x).symm
    _ = _ := by rw [Matrix.mul_assoc (adj (rho x).val * form), Units.mul_inv, mul_one]

/-- The twist around the first three punctures. -/
def diskTwist : Braid := (sigma s2 * sigma s1) ^ 3

/-- Commute the disk twist with the transported first half-twist. -/
def candidate (w : Braid) : Braid := ⁅diskTwist, w * sigma s1 * w⁻¹⁆

private noncomputable def firstAxis : M := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

private noncomputable def band : M :=
  !![0, 0, 1; 0, 0, 1 + t; 0, 0, 1 + t + t^2]

private theorem form_band :
    form * band = !![0, 0, 0; 0, 0, 0; 0, 0, -(1 + t)*(1 + t^2)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [band, form, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem first_form : genMatrix s1 = 1 + firstAxis * form := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [genMatrix, firstAxis, form]

private theorem disk_form : (rho diskTwist).val = t^3 • (1 : M) + (1 - t) • band := by
  simp only [diskTwist, map_pow, map_mul, Units.val_pow_eq_pow_val,
    Units.val_mul, rho_sigma]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [band, genMatrix, Matrix.mul_apply, Fin.sum_univ_three, pow_succ] <;> ring

private theorem killed_products (X : M) (hx : X 2 0 = 0) :
    band * (X * firstAxis * adj X * form) = 0 ∧
    X * firstAxis * adj X * form * band = 0 := by
  have left : band * X * firstAxis = 0 := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [band, firstAxis, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hx]
  have right : firstAxis * adj X * (form * band) = 0 := by
    rw [form_band]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [firstAxis, adj, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hx]
  constructor
  · simp only [← Matrix.mul_assoc, left, zero_mul]
  · rw [Matrix.mul_assoc X, Matrix.mul_assoc X, Matrix.mul_assoc X, Matrix.mul_assoc _ form band,
      right, mul_zero]

/-- A zero in row three, column one produces an identity Laurent matrix
for the disk-twist commutator. -/
theorem rho_candidate_eq_one (w : Braid) (hz : (rho w).val 2 0 = 0) :
    rho (candidate w) = 1 := by
  let X := (rho w).val
  let H := X * firstAxis * adj X * form
  have transport : (rho (w * sigma s1 * w⁻¹)).val = 1 + H := by
    simp only [map_mul, map_inv, Units.val_mul, rho_sigma, first_form]
    rw [mul_add, mul_one, add_mul, Units.mul_inv, ← Matrix.mul_assoc X firstAxis form,
      Matrix.mul_assoc (X * firstAxis), form_inverse, ← Matrix.mul_assoc]
  have h₀ : band * H = 0 := (killed_products X hz).1
  have h₁ : H * band = 0 := (killed_products X hz).2
  rw [candidate, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  apply Units.ext
  simp only [Units.val_mul, disk_form, transport, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, h₀, h₁, smul_zero, add_zero, smul_add]
  abel

/-! ### Laurent first-axis pairings -/

private theorem one_add_t_ne : (1+t : R) ≠ 0 := by
  intro h
  have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  simp [t, LaurentPolynomial.eval₂_T] at e

private theorem one_add_t_sq_ne : (1+t^2 : R) ≠ 0 := by
  intro h
  have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  simp [t, LaurentPolynomial.eval₂_T] at e

/-- The Squier pairing of two translated first coordinate axes. -/
noncomputable def axisPairing (x y : Braid) : R :=
  (adj (rho x).val * form * (rho y).val) 0 0

open LaurentPolynomial in
private theorem axisPairing_coords (x y : Braid) :
    let X := (rho x).val
    let Y := (rho y).val
    axisPairing x y =
      invert (X 0 0) * (-(1+t) * Y 0 0 + Y 1 0) +
      invert (X 1 0) * (t * Y 0 0 - (1+t) * Y 1 0 + Y 2 0) +
      invert (X 2 0) * (t * Y 1 0 - (1+t) * Y 2 0) := by
  simp [axisPairing, adj, form, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Simultaneously translating both axes preserves the pairing. -/
theorem axisPairing_translate (g x y : Braid) : axisPairing (g*x) (g*y) = axisPairing x y := by
  simp only [axisPairing, map_mul, Units.val_mul, adj_mul]
  rw [show (adj (rho x).val * adj (rho g).val) * form * ((rho g).val * (rho y).val) =
      adj (rho x).val * (adj (rho g).val * form * (rho g).val) * (rho y).val by
        simp only [Matrix.mul_assoc], preserves_form]

/-- A matrix commuting with the first half-twist preserves the first axis. -/
theorem axis_zero_of_commute {w : Braid} (h : Commute (rho w) (rho (sigma s1))) :
    (rho w).val 1 0 = 0 ∧ (rho w).val 2 0 = 0 := by
  constructor
  · have e := congrArg (fun X : Mˣ => X.val 1 0) h.eq
    simp [Units.val_mul, rho_sigma, genMatrix, Matrix.mul_apply, Fin.sum_univ_three] at e
    exact (mul_eq_zero.mp (show (1+t) * (rho w).val 1 0 = 0 by linear_combination -e)).resolve_left one_add_t_ne
  · have e := congrArg (fun X : Mˣ => X.val 2 0) h.eq
    simp [Units.val_mul, rho_sigma, genMatrix, Matrix.mul_apply, Fin.sum_univ_three] at e
    exact (mul_eq_zero.mp (show (1+t) * (rho w).val 2 0 = 0 by linear_combination -e)).resolve_left one_add_t_ne

/-- Preserving the first axis is enough to commute with the first half-twist. -/
theorem commute_of_axis_zero {w : Braid} (h1 : (rho w).val 1 0 = 0)
    (h2 : (rho w).val 2 0 = 0) : Commute (rho w) (rho (sigma s1)) := by
  let X := (rho w).val
  let l := X 0 0
  have left : X * firstAxis = l • firstAxis := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [X, l, firstAxis, Matrix.mul_apply, Fin.sum_univ_three, h1, h2]
  have right : firstAxis * adj X = LaurentPolynomial.invert l • firstAxis := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [X, l, adj, firstAxis, Matrix.mul_apply, Fin.sum_univ_three, h1, h2]
  have hnorm : l * LaurentPolynomial.invert l = 1 := by
    simpa [l, X, h2] using first_column_norm_on_edge_plane w h1
  apply mul_inv_eq_iff_eq_mul.mp
  change rho w * rho (sigma s1) * (rho w)⁻¹ = rho (sigma s1)
  apply Units.ext
  simp only [Units.val_mul, rho_sigma, first_form]
  rw [mul_add, mul_one, add_mul, Units.mul_inv, ← Matrix.mul_assoc X firstAxis form,
    Matrix.mul_assoc (X * firstAxis), form_inverse, ← Matrix.mul_assoc,
    left, smul_mul_assoc, right, smul_smul, hnorm, one_smul]

private theorem first_column_transport {u v : Braid} (h : Commute (rho (u⁻¹*v)) (rho (sigma s1)))
    (i : Fin 3) : (rho v).val i 0 = (rho (u⁻¹*v)).val 0 0 * (rho u).val i 0 := by
  obtain ⟨h1,h2⟩ := axis_zero_of_commute h
  have he : rho v = rho u * rho (u⁻¹*v) := by simp
  have hm := congrArg (fun X : Mˣ => X.val i 0) he
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, h1, h2, mul_zero, add_zero] at hm
  exact hm.trans (mul_comm _ _)

/-- The pairing vanishes on alternate representatives of the same two orbit
axes whenever it vanishes on the original representatives. -/
theorem axisPairing_zero_of_representatives {u v x y : Braid}
    (hx : Commute (rho (u⁻¹*x)) (rho (sigma s1)))
    (hy : Commute (rho (v⁻¹*y)) (rho (sigma s1)))
    (hz : axisPairing u v = 0) : axisPairing x y = 0 := by
  have e : axisPairing x y = LaurentPolynomial.invert ((rho (u⁻¹*x)).val 0 0) *
      (rho (v⁻¹*y)).val 0 0 * axisPairing u v := by
    simp only [axisPairing_coords, first_column_transport hx, first_column_transport hy, map_mul]
    ring
  rw [e,hz,mul_zero]

private theorem foldB_col (i : Fin 3) : (rho foldB).val i 0 = if i=2 then t else 0 := by
  have h := rho_foldFree_of true
  rw [foldFree_of_true] at h
  rw [h]
  fin_cases i <;> simp [foldMatrix]

/-- The first axis and its positive stable-letter translate are orthogonal. -/
theorem axisPairing_base_forward : axisPairing 1 foldB = 0 := by
  simp [axisPairing_coords, foldB_col]

/-- Orthogonality of the base edge with the other orientation. -/
theorem axisPairing_base_backward : axisPairing foldB 1 = 0 := by
  simp [axisPairing_coords, foldB_col]

open Matrix LaurentPolynomial in
private theorem commute_of_proportional_columns {u v : Braid} (l : R)
    (he : ∀ i : Fin 3, (rho v).val i 0 = l * (rho u).val i 0) :
    Commute (rho (u⁻¹*v)) (rho (sigma s1)) := by
  let e : Fin 3 → R := Pi.single 0 1
  have eqVec : (rho v).val *ᵥ e = l • ((rho u).val *ᵥ e) := by
    funext i
    simpa [e, Matrix.mulVec_single, Pi.smul_apply, smul_eq_mul] using he i
  have hr : (rho (u⁻¹*v)).val *ᵥ e = l • e := by
    have eq := congrArg (fun w => (rho u)⁻¹.val *ᵥ w) eqVec
    simpa [Matrix.mulVec_mulVec, Matrix.mulVec_smul, Units.inv_mul, ← Units.val_mul,
      map_mul, map_inv] using eq
  have hr1 := congrFun hr 1
  have hr2 := congrFun hr 2
  exact commute_of_axis_zero (by simpa [e, Matrix.mulVec_single, Pi.smul_apply] using hr1)
    (by simpa [e, Matrix.mulVec_single, Pi.smul_apply] using hr2)

open LaurentPolynomial in
/-- A quadrilateral with the base edge has coinciding opposite first axes.
The common orthogonality condition reduces to a product of two coordinates. -/
theorem axis_base_square (u v : Braid) (hu : axisPairing foldB u = 0)
    (hv : axisPairing 1 v = 0) (hpair : axisPairing u v = 0) :
    Commute (rho u) (rho (sigma s1)) ∨ Commute (rho (foldB⁻¹*v)) (rho (sigma s1)) := by
  let X := (rho u).val
  let Y := (rho v).val
  let r : R := LaurentPolynomial.T (-1)
  have hr : r * t = 1 := by
    change LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 = (1 : R)
    rw [← T_add]
    rfl
  have hrt : LaurentPolynomial.invert t = r := by simp [t, r]
  have htr : LaurentPolynomial.invert r = t := by simp [t, r]
  have hr_ne : r ≠ 0 := (LaurentPolynomial.isUnit_T (R := ℤ) (-1)).ne_zero
  have hu0 : r * (t * X 1 0 - (1+t) * X 2 0) = 0 := by
    simpa [axisPairing_coords, foldB_col, hrt, X] using hu
  have hu' : t * X 1 0 = (1+t) * X 2 0 := sub_eq_zero.mp ((mul_eq_zero.mp hu0).resolve_left hr_ne)
  have hX : X 1 0 = (1+r) * X 2 0 := by
    calc
      _ = r * (t * X 1 0) := by rw [← mul_assoc, hr, one_mul]
      _ = _ := by rw [hu', ← mul_assoc, mul_add, mul_one, hr, add_comm]
  have hY : Y 1 0 = (1+t) * Y 0 0 := by
    have hv' : -(1+t) * Y 0 0 + Y 1 0 = 0 := by
      simpa [axisPairing_coords, Matrix.one_apply, Y] using hv
    linear_combination hv'
  have hp : LaurentPolynomial.invert (X 2 0) * (1+t) * (1+t^2) * Y 0 0 = 0 := by
    rw [axisPairing_coords] at hpair
    change LaurentPolynomial.invert (X 0 0) * (-(1+t) * Y 0 0 + Y 1 0) +
      LaurentPolynomial.invert (X 1 0) * (t * Y 0 0 - (1+t) * Y 1 0 + Y 2 0) +
      LaurentPolynomial.invert (X 2 0) * (t * Y 1 0 - (1+t) * Y 2 0) = 0 at hpair
    rw [hX, hY, map_mul, map_add, map_one, htr] at hpair
    linear_combination -hpair
  rcases mul_eq_zero.mp hp with he | hy
  · left
    have hz' : LaurentPolynomial.invert (X 2 0) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right one_add_t_sq_ne)).resolve_right one_add_t_ne
    have hz : X 2 0 = 0 := (LaurentPolynomial.invert (R := ℤ)).injective (by simpa using hz')
    exact commute_of_axis_zero (show X 1 0 = 0 by rw [hX,hz,mul_zero]) hz
  · right
    have hy' : Y 1 0 = 0 := by rw [hY,hy,mul_zero]
    apply commute_of_proportional_columns (Y 2 0 * r)
    intro i
    rw [foldB_col]
    fin_cases i
    · simpa using hy
    · simpa using hy'
    · change Y 2 0 = Y 2 0 * r * t
      rw [mul_assoc, hr, mul_one]

local notation "S" => sigma s1
local notation "T" => sigma s2
local notation "A" => FreeGroup.of false
local notation "B" => FreeGroup.of true

/-- Conjugation by the first Artin generator in the free folding group. -/
def shear : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i then A⁻¹ * B else A

private def middle : FreeGroup Bool →* FreeGroup Bool :=
  FreeGroup.lift fun i => if i then B * A⁻¹ * B else B

private theorem shear_spec (w : FreeGroup Bool) :
    foldFree (shear w) = MulAut.conj S (foldFree w) := by
  have h : foldFree.comp shear = (MulAut.conj S).toMonoidHom.comp foldFree := by
    apply FreeGroup.ext_hom
    intro i
    cases i
    · simpa [shear] using conj_s1_foldA.symm
    · simpa [shear] using conj_s1_foldB.symm
  exact DFunLike.congr_fun h w

private theorem middle_spec (w : FreeGroup Bool) :
    foldFree (middle w) = MulAut.conj T (foldFree w) := by
  have h : foldFree.comp middle = (MulAut.conj T).toMonoidHom.comp foldFree := by
    apply FreeGroup.ext_hom
    intro i
    cases i
    · simp [middle]
      rfl
    · simpa [middle] using conj_s2_foldB.symm
  exact DFunLike.congr_fun h w

private def pairAction : FreeGroup Bool →* FreeGroup Bool := middle.comp shear

private theorem pairAction_spec (w : FreeGroup Bool) :
    foldFree (pairAction w) = MulAut.conj (T * S) (foldFree w) := by
  change foldFree (middle (shear w)) = _
  rw [middle_spec, shear_spec, map_mul, MulAut.mul_apply]

private def diskAction : FreeGroup Bool →* FreeGroup Bool :=
  pairAction.comp (pairAction.comp pairAction)

private theorem diskAction_spec (w : FreeGroup Bool) :
    foldFree (diskAction w) = MulAut.conj diskTwist (foldFree w) := by
  simp [diskAction, pairAction_spec, diskTwist, pow_succ, MulAut.mul_apply]

private theorem diskComm : Commute diskTwist S := by
  have h : T * S * T = S * T * S := sigma121.symm
  have hs : (T * S * T) * S = T * (T * S * T) := by
    simpa only [mul_assoc] using congrArg (fun x => T * x) h.symm
  have ht : (T * S * T) * T = S * (T * S * T) := by
    simpa only [mul_assoc] using congrArg (fun x => x * T) h
  have hd : diskTwist = (T * S * T) * (T * S * T) := by
    change (T * S)^3 = _
    calc
      _ = (T * S * T) * (S * T * S) := by simp [pow_succ, mul_assoc]
      _ = _ := by rw [← h]
  change diskTwist * S = S * diskTwist
  rw [hd, mul_assoc, hs, ← mul_assoc, ht, mul_assoc]

/-- The free folding word that represents the candidate commutator. -/
def candidateWord (w : FreeGroup Bool) : FreeGroup Bool :=
  let d := w * (shear w)⁻¹
  diskAction d * d⁻¹

theorem candidate_eq_foldFree (w : FreeGroup Bool) :
    candidate (foldFree w) = foldFree (candidateWord w) := by
  let d := w * (shear w)⁻¹
  have hd : foldFree d * S = foldFree w * S * (foldFree w)⁻¹ := by
    dsimp only [d]
    rw [map_mul, map_inv, shear_spec, MulAut.conj_apply]
    group
  calc
    candidate (foldFree w) = ⁅diskTwist, foldFree d * S⁆ := by rw [candidate, hd]
    _ = ⁅diskTwist, foldFree d⁆ := by
      rw [commutatorElement_mul_right_eq_mul_conj, diskComm.commutator_eq]
      simp [mul_assoc]
    _ = foldFree (candidateWord w) := by
      change _ = foldFree (diskAction d * d⁻¹)
      calc
        _ = (MulAut.conj diskTwist (foldFree d)) * (foldFree d)⁻¹ := by
          rw [commutatorElement_def, MulAut.conj_apply]
        _ = foldFree (diskAction d) * (foldFree d)⁻¹ := by rw [diskAction_spec]
        _ = _ := by simp

/-- One Laurent entry and a freely reduced candidate word suffice for a
four-strand Burau kernel witness. -/
theorem unfaithful_of_entry (w : FreeGroup Bool)
    (hz : (rho (foldFree w)).val 2 0 = 0) (hn : candidateWord w ≠ 1) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  refine ⟨candidate (foldFree w), ?_, rho_candidate_eq_one _ hz⟩
  rw [candidate_eq_foldFree, ← foldFree.map_one]
  exact fun h => hn (foldFree_injective h)

/-- The folding word corresponding to the peripheral commutator. -/
def peripheral : FreeGroup Bool := B⁻¹ * A * B * A⁻¹

private theorem diskAction_square (w : FreeGroup Bool) :
    diskAction (diskAction w) = MulAut.conj peripheral w := by
  have h : diskAction.comp diskAction = (MulAut.conj peripheral).toMonoidHom := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [diskAction, pairAction, middle, shear, peripheral, MulAut.conj_apply] <;> group
  exact DFunLike.congr_fun h w

private def heightA : Heisenberg →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd p.x
  map_one' := rfl
  map_mul' _ _ := rfl

private def heightB : Heisenberg →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd p.y
  map_one' := rfl
  map_mul' _ _ := rfl

private def centralHeight : Multiplicative ℤ →* Heisenberg where
  toFun z := ⟨0, 0, z.toAdd⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp

private theorem heisenberg_power_one {p : Heisenberg} {n : ℤ}
    (hn : n ≠ 0) (h : p ^ n = 1) : p = 1 := by
  have hx := congrArg (fun v => (heightA v).toAdd) h
  have hy := congrArg (fun v => (heightB v).toAdd) h
  simp only [map_zpow, map_one] at hx hy
  have hx' : n * p.x = 0 := by simpa [heightA, zsmul_eq_mul, mul_comm] using hx
  have hy' : n * p.y = 0 := by simpa [heightB, zsmul_eq_mul, mul_comm] using hy
  have h0 : p = centralHeight (Multiplicative.ofAdd p.area) := by
    ext
    · exact (mul_eq_zero.mp hx').resolve_left hn
    · exact (mul_eq_zero.mp hy').resolve_left hn
    · rfl
  rw [h0, ← map_zpow] at h
  have ha := congrArg Heisenberg.area h
  have ha' : n * p.area = 0 := by simpa [centralHeight, zsmul_eq_mul, mul_comm] using ha
  rw [h0, (mul_eq_zero.mp ha').resolve_left hn]
  exact centralHeight.map_one

private theorem peripheral_height :
    heisenbergQuotient peripheral = centralHeight (Multiplicative.ofAdd 1) := by
  ext <;> simp [heisenbergQuotient, peripheral, Heisenberg.step, centralHeight]

private theorem peripheral_heisenberg : heisenbergQuotient peripheral ≠ 1 := by
  rw [peripheral_height]
  intro h
  have hc := congrArg Heisenberg.area h
  simp [centralHeight] at hc

private theorem a_heisenberg : heisenbergQuotient A ≠ 1 := by
  intro h
  have hx := congrArg Heisenberg.x h
  simp [heisenbergQuotient, Heisenberg.step] at hx

private theorem kernel_word_commutes {x w : FreeGroup Bool}
    (hx : heisenbergQuotient x ≠ 1)
    (hw : rho (foldFree w) = 1) (h : Commute x w) : w = 1 := by
  obtain ⟨r, m, n, hm, hn⟩ := IsFreeGroup.commute_iff_exists_zpow.mp h
  by_cases hzero : n = 0
  · simp [hn, hzero]
  have hqn : (heisenbergQuotient r)^n = 1 := by
    rw [← map_zpow, ← hn]
    exact heisenberg_eq_one_of_rho_eq_one hw
  have hqr := heisenberg_power_one hzero hqn
  exact False.elim (hx (by simp [hm, hqr]))

private theorem shear_fixed_of_kernel
    (test : ∀ w : FreeGroup Bool, (rho (foldFree w)).val 2 0 = 0 → candidateWord w = 1)
    (w : FreeGroup Bool) (hw : rho (foldFree w) = 1) : shear w = w := by
  let d := w * (shear w)⁻¹
  have hd : rho (foldFree d) = 1 := by
    simp [d, shear_spec, MulAut.conj_apply, hw]
  have hentry : (rho (foldFree w)).val 2 0 = 0 := by simp [hw]
  have hfixed : diskAction d = d :=
    mul_inv_eq_one.mp (test w hentry)
  have hcomm : Commute peripheral d :=
    mul_inv_eq_iff_eq_mul.mp (show MulAut.conj peripheral d = d by
      rw [← diskAction_square, hfixed, hfixed])
  exact (mul_inv_eq_one.mp (kernel_word_commutes peripheral_heisenberg hd hcomm)).symm

/-- The vanishing single-entry test with the explicit free-word certificate
is equivalent to the full four-strand faithfulness problem. -/
theorem faithful_iff_single_entry :
    Faithful ↔
      ∀ w : FreeGroup Bool, (rho (foldFree w)).val 2 0 = 0 → candidateWord w = 1 := by
  constructor
  · intro inj w hz
    have hc : candidate (foldFree w) = 1 :=
      inj ((rho_candidate_eq_one _ hz).trans rho.map_one.symm)
    rw [candidate_eq_foldFree, ← foldFree.map_one] at hc
    exact foldFree_injective hc
  · intro test
    apply faithful_iff_free.mpr
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    have hw' : rho (foldFree w) = 1 := hw
    let v := B⁻¹ * w * B
    have hv : rho (foldFree v) = 1 := by simp [v, hw']
    have hfix := shear_fixed_of_kernel test v hv
    have hb : shear B = A⁻¹ * B := FreeGroup.lift_apply_of
    have hconj : MulAut.conj A w = w := by
      apply (MulAut.conj B⁻¹).injective
      simpa [v, MulAut.conj_apply, hb, shear_fixed_of_kernel test w hw', mul_assoc] using hfix
    have hcomm : Commute A w := mul_inv_eq_iff_eq_mul.mp hconj
    exact Subgroup.mem_bot.mpr (kernel_word_commutes a_heisenberg hw' hcomm)

/-! ## Projective last-row criterion -/

private theorem det_form_ne_zero : form.det ≠ 0 := by
  have h : form.det = -(1+t)*(1+t^2) := by
    simp [form, Matrix.det_fin_three]
    ring
  rw [h]
  intro eq
  have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) eq
  norm_num [t, LaurentPolynomial.eval₂_T] at e

private theorem form_left_injective : Function.Injective (fun X : M => form * X) := by
  intro X Y h
  have e := congrArg (fun Z : M => form.adjugate * Z) h
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul] at e
  apply Matrix.ext
  intro i j
  exact mul_left_cancel₀ det_form_ne_zero (congrArg (fun Z : M => Z i j) e)

private theorem band_entry_ne_zero : (1 + t + t^2 : R) ≠ 0 := by
  intro h
  have e := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  norm_num [t, LaurentPolynomial.eval₂_T] at e

private theorem band_commute_of_lower_row (x : Braid)
    (hx : (rho x).val 2 0 = 0) (hy : (rho x).val 2 1 = 0) :
    Commute band (rho x).val := by
  let X := (rho x).val
  let z := X 2 2
  let b := (LaurentPolynomial.invert (R := ℤ)) z
  have hband : band * X = z • band := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [band, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_three, X, z, hx, hy, mul_comm]
  have hadj : adj X * (form * band) = b • (form * band) := by
    rw [form_band]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [adj, X, b, z, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_three, hx, hy]
  have hinv : (rho x)⁻¹.val * band = b • band := by
    apply form_left_injective
    change form * ((rho x)⁻¹.val * band) = form * (b • band)
    calc
      _ = adj X * (form * band) := by
        rw [← Matrix.mul_assoc, form_inverse, Matrix.mul_assoc]
      _ = b • (form * band) := hadj
      _ = form * (b • band) := by rw [mul_smul_comm]
  have hscaled : band = b • (X * band) := by
    have e := congrArg (fun Y : M => X * Y) hinv
    change (rho x).val * ((rho x)⁻¹.val * band) = (rho x).val * (b • band) at e
    simpa only [← Matrix.mul_assoc, Units.mul_inv, one_mul, mul_smul_comm] using e
  have h22 : (X * band) 2 2 = z * (1+t+t^2) := by
    simp [X, z, band, Matrix.mul_apply, Fin.sum_univ_three, hx, hy]
  have hbz : b * z = 1 := by
    have e := congrArg (fun Y : M => Y 2 2) hscaled
    change (1+t+t^2) = b * (X * band) 2 2 at e
    rw [h22, ← mul_assoc] at e
    apply mul_right_cancel₀ band_entry_ne_zero
    simpa using e.symm
  change band * X = X * band
  calc
    band * X = z • band := hband
    _ = z • (b • (X * band)) := congrArg (fun Y : M => z • Y) hscaled
    _ = X * band := by rw [smul_smul, mul_comm z b, hbz, one_smul]

/-- A Burau matrix commutes with the three-puncture twist exactly when
its last row vanishes in the first two columns. -/
theorem rho_commutes_disk_iff (x : Braid) :
    Commute (rho diskTwist) (rho x) ↔ (rho x).val 2 0 = 0 ∧ (rho x).val 2 1 = 0 := by
  constructor
  · intro h
    have e := congrArg Units.val h.eq
    simp only [Units.val_mul, disk_form, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one] at e
    have q := add_left_cancel e
    have ht : (1 - t : R) ≠ 0 := by
      intro eq
      have hne := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1 : ℤˣ)) eq
      norm_num [t, LaurentPolynomial.eval₂_T] at hne
    constructor
    · have h0 := congrArg (fun Y : M => Y 0 0) q
      have hz : (1-t) * (rho x).val 2 0 = 0 := by
        simpa [band, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using h0
      exact (mul_eq_zero.mp hz).resolve_left ht
    · have h1 := congrArg (fun Y : M => Y 0 1) q
      have hz : (1-t) * (rho x).val 2 1 = 0 := by
        simpa [band, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using h1
      exact (mul_eq_zero.mp hz).resolve_left ht
  · rintro ⟨hx, hy⟩
    have h := (band_commute_of_lower_row x hx hy).eq
    apply Units.ext
    simp only [Units.val_mul, disk_form, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, h]

/-- The free folding word for the commutator with the subdisk twist. -/
def rowCandidateWord (w : FreeGroup Bool) : FreeGroup Bool :=
  diskAction w * w⁻¹

theorem folded_row_candidate (w : FreeGroup Bool) :
    foldFree (rowCandidateWord w) = ⁅diskTwist, foldFree w⁆ := by
  simp [rowCandidateWord, diskAction_spec, MulAut.conj_apply, commutatorElement_def]

theorem unfaithful_of_row_zero (w : FreeGroup Bool)
    (hx : (rho (foldFree w)).val 2 0 = 0) (hy : (rho (foldFree w)).val 2 1 = 0)
    (hn : rowCandidateWord w ≠ 1) : ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  refine ⟨foldFree (rowCandidateWord w), ?_, ?_⟩
  · intro h
    exact hn (foldFree_injective (h.trans foldFree.map_one.symm))
  · rw [folded_row_candidate, map_commutatorElement]
    exact ((rho_commutes_disk_iff _).2 ⟨hx, hy⟩).commutator_eq

/-- Faithfulness is equivalent to the projective last-row stabilizer test
for the folded representation. -/
theorem faithful_iff_row_stabilizer :
    Faithful ↔
      ∀ w : FreeGroup Bool,
        (rho (foldFree w)).val 2 0 = 0 → (rho (foldFree w)).val 2 1 = 0 → rowCandidateWord w = 1 := by
  constructor
  · intro h w hx hy
    by_contra hn
    obtain ⟨g, hg, hgρ⟩ := unfaithful_of_row_zero w hx hy hn
    exact hg (h (hgρ.trans rho.map_one.symm))
  · intro he
    apply faithful_iff_free.mpr
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    have hw' : rho (foldFree w) = 1 := hw
    have hd : diskAction w = w := mul_inv_eq_one.mp (he w (by simp [hw']) (by simp [hw']))
    have hc : Commute peripheral w :=
      mul_inv_eq_iff_eq_mul.mp (show MulAut.conj peripheral w = w by rw [← diskAction_square, hd, hd])
    exact Subgroup.mem_bot.mpr (kernel_word_commutes peripheral_heisenberg hw' hc)

/-- The peripheral commutator generates the cyclic subgroup that gives
trivial projective-row candidates. -/
theorem rowCandidateWord_eq_one_iff (w : FreeGroup Bool) :
    rowCandidateWord w = 1 ↔ w ∈ Subgroup.zpowers peripheral := by
  constructor
  · intro h
    have hd : diskAction w = w := mul_inv_eq_one.mp h
    have hc : Commute peripheral w :=
      mul_inv_eq_iff_eq_mul.mp (show MulAut.conj peripheral w = w by rw [← diskAction_square, hd, hd])
    obtain ⟨r, m, n, hm, hn⟩ := IsFreeGroup.commute_iff_exists_zpow.mp hc
    have hm0 : m ≠ 0 := by
      intro hz
      have hL : peripheral = 1 := by simp [hm, hz]
      exact peripheral_heisenberg (hL ▸ map_one _)
    have hQ : heisenbergQuotient r ^ m = centralHeight (Multiplicative.ofAdd 1) := by
      rw [← map_zpow, ← hm, peripheral_height]
    have hx := congrArg (fun p => (heightA p).toAdd) hQ
    have hy := congrArg (fun p => (heightB p).toAdd) hQ
    simp only [map_zpow] at hx hy
    have hx' : m * (heisenbergQuotient r).x = 0 := by
      simpa [heightA, centralHeight, zsmul_eq_mul, mul_comm] using hx
    have hy' : m * (heisenbergQuotient r).y = 0 := by
      simpa [heightB, centralHeight, zsmul_eq_mul, mul_comm] using hy
    have hR : heisenbergQuotient r =
        centralHeight (Multiplicative.ofAdd (heisenbergQuotient r).area) := by
      ext
      · exact (mul_eq_zero.mp hx').resolve_left hm0
      · exact (mul_eq_zero.mp hy').resolve_left hm0
      · rfl
    rw [hR, ← map_zpow] at hQ
    have harea := congrArg Heisenberg.area hQ
    have hmul : m * (heisenbergQuotient r).area = 1 := by
      simpa [centralHeight, zsmul_eq_mul, mul_comm] using harea
    have hsign : m = 1 ∨ m = -1 :=
      Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨_, hmul.symm⟩)
    rcases hsign with hsign | hsign
    · exact ⟨n, by simp [hm, hn, hsign]⟩
    · refine ⟨-n, ?_⟩
      change peripheral ^ (-n) = w
      rw [hm, hsign, ← zpow_mul]
      simpa using hn.symm
  · have hfix : diskAction peripheral = peripheral := by
      simp [diskAction, pairAction, middle, shear, peripheral]; group
    rintro ⟨k, rfl⟩
    simp [rowCandidateWord, hfix]

/-- The braid centralizer of the disk twist within the folding group. -/
theorem fold_commutes_disk_iff (w : FreeGroup Bool) :
    Commute diskTwist (foldFree w) ↔ w ∈ Subgroup.zpowers peripheral := by
  rw [← rowCandidateWord_eq_one_iff]
  change (diskTwist * foldFree w = foldFree w * diskTwist) ↔ _
  rw [← commutatorElement_eq_one_iff_mul_comm, ← folded_row_candidate]
  exact ⟨fun h => foldFree_injective (h.trans foldFree.map_one.symm),
    fun h => by simp [h]⟩

/-- Nonzero powers of the peripheral word have nonidentity Burau matrix. -/
theorem rho_peripheral_power_eq_one_iff (k : ℤ) :
    rho (foldFree (peripheral ^ k)) = 1 ↔ k = 0 := by
  constructor
  · intro h
    have hq := heisenberg_eq_one_of_rho_eq_one h
    rw [map_zpow, peripheral_height, ← map_zpow] at hq
    simpa [centralHeight] using congrArg Heisenberg.area hq
  · intro h
    simp [h]

/-- Faithfulness is equivalent to having no folded projective last-row
stabilizers beyond the cyclic peripheral subgroup. -/
theorem faithful_iff_row_powers :
    Faithful ↔
      ∀ w : FreeGroup Bool, ((rho (foldFree w)).val 2 0 = 0 ∧ (rho (foldFree w)).val 2 1 = 0) ↔
        w ∈ Subgroup.zpowers peripheral := by
  rw [faithful_iff_row_stabilizer]
  simp only [rowCandidateWord_eq_one_iff]
  constructor
  · intro h w
    refine ⟨fun hw => h w hw.1 hw.2, fun hw => ?_⟩
    exact (rho_commutes_disk_iff _).1 (((fold_commutes_disk_iff w).2 hw).map rho)
  · exact fun h w hx hy => (h w).1 ⟨hx, hy⟩

/-- Projective equality of the last rows, expressed by exact Laurent cross products. -/
def SameProjectiveRow (u v : FreeGroup Bool) : Prop :=
  ∀ i j : Fin 3,
    (rho (foldFree u)).val 2 i * (rho (foldFree v)).val 2 j =
    (rho (foldFree u)).val 2 j * (rho (foldFree v)).val 2 i

/-- Equal projective last rows give a quotient with zero last-row
entries in the first two columns. The hypothesis uses exact Laurent
cross products. -/
theorem lower_row_of_cross_products (u v : FreeGroup Bool)
    (h : SameProjectiveRow u v) :
    (rho (foldFree (u * v⁻¹))).val 2 0 = 0 ∧ (rho (foldFree (u * v⁻¹))).val 2 1 = 0 := by
  let U := (rho (foldFree u)).val
  let V := (rho (foldFree v)).val
  let Vinv := (rho (foldFree v))⁻¹.val
  have hv : V * Vinv = 1 := Units.mul_inv _
  have exists_nonzero : ∃ j, V 2 j ≠ 0 := by
    by_contra! hzero
    have e := congrArg (fun X : M => X 2 2) hv
    simp [Matrix.mul_apply, hzero] at e
  obtain ⟨k, hk⟩ := exists_nonzero
  have hcomm (i : Fin 3) : V 2 k * U 2 i = U 2 k * V 2 i := by
    simpa [U, V, mul_comm] using h i k
  have vanish (j : Fin 3) (hj : j ≠ 2) : (U * Vinv) 2 j = 0 := by
    have e : V 2 k * (U * Vinv) 2 j = U 2 k * (V * Vinv) 2 j := by
      simp only [Matrix.mul_apply, Fin.sum_univ_three, mul_add, ← mul_assoc, hcomm]
    rw [hv, Matrix.one_apply, ite_eq_right (Ne.symm hj), mul_zero] at e
    exact mul_left_cancel₀ hk (by simpa using e)
  simp only [map_mul, map_inv, Units.val_mul]
  exact ⟨vanish 0 (by decide), vanish 1 (by decide)⟩

/-- The certificate for a projective-row collision found by splitting words. -/
theorem unfaithful_of_row_collision (u v : FreeGroup Bool)
    (h : SameProjectiveRow u v)
    (hn : u * v⁻¹ ∉ Subgroup.zpowers peripheral) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  obtain ⟨hu, hv⟩ := lower_row_of_cross_products u v h
  exact unfaithful_of_row_zero _ hu hv (fun e => hn ((rowCandidateWord_eq_one_iff _).1 e))

/-- A double-zero quotient row implies vanishing projective cross products. -/
theorem cross_products_of_lower_row (u v : FreeGroup Bool)
    (hx : (rho (foldFree (u * v⁻¹))).val 2 0 = 0)
    (hy : (rho (foldFree (u * v⁻¹))).val 2 1 = 0) : SameProjectiveRow u v := by
  intro i j
  have hdiv : rho (foldFree (u * v⁻¹)) * rho (foldFree v) = rho (foldFree u) := by
    simp
  have hrow (k : Fin 3) :
      (rho (foldFree u)).val 2 k =
        (rho (foldFree (u * v⁻¹))).val 2 2 * (rho (foldFree v)).val 2 k := by
    have hm := congrArg (fun x : Mˣ => x.val 2 k) hdiv
    simpa only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three, hx, hy, zero_mul, zero_add]
      using hm.symm
  rw [hrow i, hrow j]
  ring

/-- Faithfulness is equivalent to separating peripheral cosets by their
projective Burau last rows. -/
theorem faithful_iff_projective_separation :
    Faithful ↔ ∀ u v : FreeGroup Bool,
      SameProjectiveRow u v ↔ u * v⁻¹ ∈ Subgroup.zpowers peripheral := by
  rw [faithful_iff_row_powers]
  constructor
  · intro h u v
    exact ⟨fun hp => (h _).1 (lower_row_of_cross_products u v hp),
      fun hz => cross_products_of_lower_row u v ((h _).2 hz).1 ((h _).2 hz).2⟩
  · intro h w
    simpa using show
      ((rho (foldFree (w * 1⁻¹))).val 2 0 = 0 ∧ (rho (foldFree (w * 1⁻¹))).val 2 1 = 0) ↔
        w * 1⁻¹ ∈ Subgroup.zpowers peripheral from
      ⟨fun hz => (h w 1).1 (cross_products_of_lower_row w 1 hz.1 hz.2),
        fun hp => lower_row_of_cross_products w 1 ((h w 1).2 hp)⟩

private theorem split_ball (w : FreeGroup Bool) (n : ℕ) (hw : w.norm ≤ 2 * n) :
    ∃ u v : FreeGroup Bool, u.norm ≤ n ∧ v.norm ≤ n ∧ u * v⁻¹ = w := by
  let u := FreeGroup.mk (w.toWord.take n)
  let v := FreeGroup.mk (w.toWord.drop n)
  refine ⟨u, v⁻¹, ?_, ?_, ?_⟩
  · exact FreeGroup.norm_mk_le.trans (by simp)
  · rw [FreeGroup.norm_inv_eq]
    apply FreeGroup.norm_mk_le.trans
    rw [List.length_drop]
    change w.toWord.length ≤ 2 * n at hw
    omega
  · simp only [u, v, inv_inv, FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]

/-- Comparing projective last rows on the half-ball suffices to exclude
non-peripheral stabilizers through twice the checked radius. -/
theorem row_stabilizers_of_ball (n : ℕ)
    (test : ∀ u v : FreeGroup Bool, u.norm ≤ n → v.norm ≤ n →
      SameProjectiveRow u v →
        u * v⁻¹ ∈ Subgroup.zpowers peripheral)
    (w : FreeGroup Bool) (hsize : w.norm ≤ 2 * n)
    (hx : (rho (foldFree w)).val 2 0 = 0) (hy : (rho (foldFree w)).val 2 1 = 0) :
    w ∈ Subgroup.zpowers peripheral := by
  obtain ⟨u, v, hu, hv, hprod⟩ := split_ball w n hsize
  rw [← hprod] at hx hy ⊢
  exact test u v hu hv (cross_products_of_lower_row u v hx hy)

private def heightParity : Heisenberg →* Multiplicative (ZMod 2) where
  toFun p := Multiplicative.ofAdd ((p.x : ZMod 2) + (p.y : ZMod 2))
  map_one' := by decide
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    change ((p.x + q.x : ℤ) : ZMod 2) + ((p.y + q.y : ℤ) : ZMod 2) =
      ((p.x : ZMod 2) + (p.y : ZMod 2)) + ((q.x : ZMod 2) + (q.y : ZMod 2))
    simp only [Int.cast_add]
    abel

private theorem length_mod_two (xs : List (Bool × Bool)) :
    (heightParity (heisenbergQuotient (FreeGroup.mk xs))).toAdd = (xs.length : ZMod 2) := by
  let parity : FreeGroup Bool →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have hfactor : heightParity.comp heisenbergQuotient = parity := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> decide
  change ((heightParity.comp heisenbergQuotient) (FreeGroup.mk xs)).toAdd = _
  rw [hfactor]
  have hsign (x : Bool × Bool) :
      cond x.2 (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd 1)⁻¹ =
        Multiplicative.ofAdd 1 := by
    cases x.2 <;> decide +revert
  change ((FreeGroup.lift (fun _ : Bool => Multiplicative.ofAdd (1 : ZMod 2))
    (FreeGroup.mk xs)).toAdd) = _
  rw [FreeGroup.lift_mk]
  simp only [hsign]
  induction xs with
  | nil => decide
  | cons x xs ih =>
    change (1 : ZMod 2) + ((xs.map (fun _ => Multiplicative.ofAdd (1 : ZMod 2))).prod).toAdd =
      ((xs.length + 1 : ℕ) : ZMod 2)
    rw [ih, Nat.cast_add, Nat.cast_one, add_comm]

/-- Kernel words have even reduced length in the folding basis. -/
theorem even_fold_length_of_rho_eq_one {w : FreeGroup Bool}
    (h : rho (foldFree w) = 1) : Even w.norm := by
  have hnorm := length_mod_two w.toWord
  rw [FreeGroup.mk_toWord, heisenberg_eq_one_of_rho_eq_one h, map_one] at hnorm
  have hzero : (w.norm : ZMod 2) = 0 := hnorm.symm
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff w.norm 2).mp hzero)

/-- Half-ball projective separation modulo the peripheral subgroup
excludes all nonidentity folding kernel words through length `2 * n + 1`. -/
theorem kernel_word_eq_one_of_row_ball (n : ℕ)
    (test : ∀ u v : FreeGroup Bool, u.norm ≤ n → v.norm ≤ n →
      SameProjectiveRow u v →
        u * v⁻¹ ∈ Subgroup.zpowers peripheral)
    (w : FreeGroup Bool) (hsize : w.norm ≤ 2 * n + 1)
    (h : rho (foldFree w) = 1) : w = 1 := by
  have hcut : w.norm ≤ 2 * n := by
    obtain ⟨k, hk⟩ := even_fold_length_of_rho_eq_one h
    omega
  obtain ⟨m, hm⟩ := row_stabilizers_of_ball n test w hcut (by simp [h]) (by simp [h])
  change peripheral ^ m = w at hm
  have hmzero := (rho_peripheral_power_eq_one_iff m).1 (hm ▸ h)
  simp [← hm, hmzero]

/-! ## Outer half-twist pairing -/

private def outer (third : Bool) : Gen := if third then s3 else s1

private def outerIndex (third : Bool) : Fin 3 := if third then 2 else 0

/-- Laurent pairing of the first half-twist axis with a transported outer axis.
The flag selects the third axis when true and the first axis otherwise. -/
noncomputable def outerPairing (third : Bool) (w : Braid) : R :=
  (form * (rho w).val) 0 (outerIndex third)

theorem outerPairing_eq_vecMul (third : Bool) (w : Braid) :
    outerPairing third w =
      Matrix.vecMul (![(-(1+t)), 1, 0] : Fin 3 → R) (rho w).val (if third then 2 else 0) := by
  simp [outerPairing, outerIndex, form, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_three]

private noncomputable def outerAxis (third : Bool) : M :=
  if third then !![0, 0, 0; 0, 0, 0; 0, 0, 1] else firstAxis

private theorem outer_form (third : Bool) : genMatrix (outer third) = 1 + outerAxis third * form := by
  cases third
  · exact first_form
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [outer, outerAxis, genMatrix, form]

private theorem adj_outerAxis (third : Bool) : adj (outerAxis third) = outerAxis third := by
  cases third <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [adj, outerAxis, firstAxis]

private theorem adj_form_eq : adj form = (LaurentPolynomial.T (-1) : R) • form := by
  let u : R := LaurentPolynomial.T (-1)
  have ht : t * u = 1 := by
    change LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) = (1 : R)
    rw [← LaurentPolynomial.T_add]
    rfl
  have htu : u * t = 1 := by rw [mul_comm, ht]
  have hbar : LaurentPolynomial.invert t = u := by simp [t, u]
  change adj form = u • form
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [adj, form, hbar, mul_add, htu, Matrix.smul_apply] <;> ring

/-- A zero of the outer half-twist pairing makes the two transported
reflections commute as integral Laurent matrices. -/
theorem rho_outer_commutator_eq_one (third : Bool) (w : Braid)
    (hz : outerPairing third w = 0) :
    rho ⁅sigma s1,w * sigma (outer third) * w⁻¹⁆ = 1 := by
  change (form * (rho w).val) 0 (outerIndex third) = 0 at hz
  let X := (rho w).val
  let E := outerAxis third
  let H := X * E * adj X * form
  have killed : firstAxis * (form * X) * E = 0 := by
    apply Matrix.ext
    intro i j
    cases third <;> fin_cases i <;> fin_cases j <;>
      simp [firstAxis, E, outerAxis, X, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_three] at hz ⊢ <;> simpa [outerIndex] using hz
  have dualKilled : E * adj X * form * firstAxis = 0 := by
    let u := (LaurentPolynomial.T (-1) : R)
    have hu : u ≠ 0 := (LaurentPolynomial.isUnit_T (R := ℤ) (-1)).ne_zero
    have ht := congrArg adj killed
    change adj (firstAxis * (form * X) * outerAxis third) = adj 0 at ht
    have ha : adj firstAxis = firstAxis := adj_outerAxis false
    have ho : adj (0 : M) = 0 := by simp [adj]
    rw [adj_mul, adj_mul, adj_mul, ha, adj_outerAxis, adj_form_eq, ho] at ht
    apply smul_right_injective M hu
    simpa only [E, u, Matrix.mul_assoc, smul_mul_assoc, mul_smul_comm, smul_zero] using ht
  have left : (firstAxis * form) * H = 0 := by
    have e := congrArg (fun Y : M => Y * adj X * form) killed
    simpa [H, Matrix.mul_assoc] using e
  have right : H * (firstAxis * form) = 0 := by
    have e := congrArg (fun Y : M => X * Y * form) dualKilled
    simpa [H, Matrix.mul_assoc] using e
  have transport : (rho (w * sigma (outer third) * w⁻¹)).val = 1 + H := by
    simp only [map_mul, map_inv, Units.val_mul, rho_sigma, outer_form]
    rw [mul_add, mul_one, add_mul, Units.mul_inv, ← Matrix.mul_assoc X E form,
      Matrix.mul_assoc (X * E), form_inverse, ← Matrix.mul_assoc]
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  apply Units.ext
  simp only [Units.val_mul, rho_sigma, first_form, transport, mul_add, add_mul,
    mul_one, one_mul, left, right, add_zero]
  abel

private def outerTransport (third : Bool) (w : FreeGroup Bool) : FreeGroup Bool :=
  w * (if third then FreeGroup.of false else 1) * (shear w)⁻¹

private theorem fold_outerTransport (third : Bool) (w : FreeGroup Bool) :
    foldFree (outerTransport third w) * sigma s1 = foldFree w * sigma (outer third) * (foldFree w)⁻¹ := by
  cases third <;>
    simp [outerTransport, outer, shear_spec, MulAut.conj_apply, foldA] <;> group

/-- Free folding expression for the outer half-twist commutator. -/
def outerCandidateWord (third : Bool) (w : FreeGroup Bool) : FreeGroup Bool :=
  shear (outerTransport third w) * (outerTransport third w)⁻¹

theorem fold_outerCandidateWord (third : Bool) (w : FreeGroup Bool) :
    foldFree (outerCandidateWord third w) =
      ⁅sigma s1,foldFree w * sigma (outer third) * (foldFree w)⁻¹⁆ := by
  rw [← fold_outerTransport]
  simp [outerCandidateWord, shear_spec, MulAut.conj_apply, commutatorElement_def]
  group

/-- An exact outer half-twist zero can certify an integral kernel braid. -/
theorem unfaithful_of_outer_pairing (third : Bool) (w : FreeGroup Bool)
    (hz : outerPairing third (foldFree w) = 0)
    (hne : outerCandidateWord third w ≠ 1) : ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  refine ⟨foldFree (outerCandidateWord third w), ?_, ?_⟩
  · intro e
    exact hne (foldFree_injective (e.trans foldFree.map_one.symm))
  · rw [fold_outerCandidateWord]
    exact rho_outer_commutator_eq_one third _ hz

private theorem commute_conjugator {g x : FreeGroup Bool}
    (h : Commute (MulAut.conj g x) x) : Commute g x := by
  by_cases hx : x = 1
  · simp [hx]
  let f := MulAut.conj g
  have hconj_ne : f x ≠ 1 := fun e => hx (f.injective (e.trans f.map_one.symm))
  have hinv_ne : f.symm x ≠ 1 := fun e => hx (f.symm.injective (e.trans f.symm.map_one.symm))
  have hinv : Commute (f.symm x) x := by
    simpa [f, MulAut.conj_symm_apply, MulAut.conj_apply, mul_assoc] using (h.symm.conj g⁻¹)
  obtain ⟨c, hc⟩ := IsFreeGroup.isCyclic_centralizer hx
  have hc0 : (c : FreeGroup Bool) ≠ 1 := by
    intro e
    obtain ⟨k, hk⟩ := hc ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
    exact hx (by simpa [e] using (congrArg Subtype.val hk).symm)
  have hcx : Commute (c : FreeGroup Bool) x :=
    Subgroup.mem_centralizer_singleton_iff.mp c.property
  have hfc : Commute (f c) x :=
    IsFreeGroup.commute_trans (by simpa [f, MulAut.conj_apply] using hcx.conj g) h hconj_ne
  have hfic : Commute (f.symm c) x :=
    IsFreeGroup.commute_trans (by simpa [f, MulAut.conj_symm_apply] using hcx.conj g⁻¹) hinv hinv_ne
  obtain ⟨m, hm'⟩ := hc ⟨f c, Subgroup.mem_centralizer_singleton_iff.mpr hfc⟩
  obtain ⟨n, hn'⟩ := hc ⟨f.symm c, Subgroup.mem_centralizer_singleton_iff.mpr hfic⟩
  have hm : f c = (c : FreeGroup Bool)^m := by simpa using (congrArg Subtype.val hm').symm
  have hn : f.symm c = (c : FreeGroup Bool)^n := by simpa using (congrArg Subtype.val hn').symm
  have hmn : m * n = 1 := (IsMulTorsionFree.zpow_right_inj hc0).mp (by
    rw [zpow_mul, ← hm, ← map_zpow, ← hn, MulEquiv.apply_symm_apply, zpow_one])
  have hmm : m * m = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hmn with hm1 | hm1 <;> simp [hm1]
  have h2 : f (f c) = c := by
    calc
      f (f c) = f ((c : FreeGroup Bool)^m) := congrArg f hm
      _ = c := by rw [map_zpow, hm, ← zpow_mul, hmm, zpow_one]
  have he : (g ^ 2) * (c : FreeGroup Bool) * (g ^ 2)⁻¹ = c := by
    rw [pow_two]
    simpa [f, MulAut.conj_apply, mul_inv_rev, mul_assoc] using h2
  by_cases hg : g = 1
  · simp [hg]
  have hg2 : g^2 ≠ 1 := fun h => hg (pow_left_injective (by decide : 2 ≠ 0) (by simpa using h))
  have hgc := IsFreeGroup.commute_trans ((Commute.refl g).pow_right 2)
    (mul_inv_eq_iff_eq_mul.mp he) hg2
  exact IsFreeGroup.commute_trans hgc hcx hc0

private def thirdDifference (w : FreeGroup Bool) : FreeGroup Bool := outerTransport true w * A⁻¹

private theorem thirdDifference_fixed
    (test : ∀ w : FreeGroup Bool, outerPairing true (foldFree w) = 0 →
      outerCandidateWord true w = 1) {w : FreeGroup Bool} (hw : rho (foldFree w) = 1) :
    shear (thirdDifference w) = thirdDifference w := by
  have ha : shear A = A := FreeGroup.lift_apply_of
  have hz : outerPairing true (foldFree w) = 0 := by simp [outerPairing, outerIndex, hw, form]
  have hf : shear (outerTransport true w) = outerTransport true w := mul_inv_eq_one.mp (test w hz)
  simp [thirdDifference, hf, ha]

private theorem thirdDifference_mul (u v : FreeGroup Bool) :
    thirdDifference (u * v) = u * thirdDifference v * u⁻¹ * thirdDifference u := by
  simp [thirdDifference, outerTransport]
  group

private theorem thirdDifference_conjA (w : FreeGroup Bool) :
    thirdDifference (MulAut.conj A w) = MulAut.conj A (thirdDifference w) := by
  have ha : shear A = A := FreeGroup.lift_apply_of
  simp [thirdDifference, outerTransport, MulAut.conj_apply, ha]
  group

private theorem commute_thirdDifference
    (test : ∀ w : FreeGroup Bool, outerPairing true (foldFree w) = 0 →
      outerCandidateWord true w = 1) {u v : FreeGroup Bool}
    (hu : rho (foldFree u) = 1) (hv : rho (foldFree v) = 1) :
    Commute ((shear u)⁻¹ * u) (thirdDifference v) := by
  have huv : rho (foldFree (u * v)) = 1 := by simp [hu, hv]
  have hf := thirdDifference_fixed test huv
  rw [thirdDifference_mul u v, map_mul, map_mul, map_mul, map_inv,
    thirdDifference_fixed test hu, thirdDifference_fixed test hv] at hf
  have eq : shear u * thirdDifference v * (shear u)⁻¹ = u * thirdDifference v * u⁻¹ :=
    mul_right_cancel hf
  apply mul_inv_eq_iff_eq_mul.mp
  calc
    _ = (shear u)⁻¹ * (u * thirdDifference v * u⁻¹) * shear u := by group
    _ = thirdDifference v := by rw [← eq]; group

/-- The outer-third pairing criterion is equivalent to integral faithfulness. -/
theorem faithful_iff_third_pairing :
    Faithful ↔ ∀ w : FreeGroup Bool, outerPairing true (foldFree w) = 0 →
      outerCandidateWord true w = 1 := by
  constructor
  · intro inj w hz
    by_contra hne
    obtain ⟨x, hx, image⟩ := unfaithful_of_outer_pairing true w hz hne
    exact hx (inj (image.trans rho.map_one.symm))
  · intro test
    apply faithful_iff_free.mpr
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro w hw
    have hw' : rho (foldFree w) = 1 := hw
    apply Subgroup.mem_bot.mpr
    have hb : shear B = A⁻¹ * B := FreeGroup.lift_apply_of
    have hv (u : FreeGroup Bool) (hu : rho (foldFree u) = 1) :
        rho (foldFree (B⁻¹ * u * B)) = 1 := by simp [hu]
    by_cases fixed : ∀ u : FreeGroup Bool, rho (foldFree u) = 1 → shear u = u
    · have hfix := fixed _ (hv w hw')
      have hcomm : Commute A w := by
        apply mul_inv_eq_iff_eq_mul.mp
        apply (MulAut.conj B⁻¹).injective
        simpa [MulAut.conj_apply, hb, fixed w hw', mul_assoc] using hfix
      exact kernel_word_commutes a_heisenberg hw' hcomm
    · push Not at fixed
      obtain ⟨u, hu, hnu⟩ := fixed
      have hC : (shear u)⁻¹ * u ≠ 1 := mt inv_mul_eq_one.mp hnu
      have hzero {v : FreeGroup Bool} (hv : rho (foldFree v) = 1) : thirdDifference v = 1 := by
        have hAv : rho (foldFree (MulAut.conj A v)) = 1 := by simp [MulAut.conj_apply, hv]
        have hfirst := commute_thirdDifference test hu hv
        have hsecond := commute_thirdDifference test hu hAv
        rw [thirdDifference_conjA] at hsecond
        have h := IsFreeGroup.commute_trans hsecond.symm hfirst hC
        have hD : rho (foldFree (thirdDifference v)) = 1 := by
          simp [thirdDifference, outerTransport, shear_spec, MulAut.conj_apply, hv]
        exact kernel_word_commutes a_heisenberg hD (commute_conjugator h)
      have htw {v : FreeGroup Bool} (hvr : rho (foldFree v) = 1) : shear v = A⁻¹ * v * A := by
        calc
          shear v = A⁻¹ * (thirdDifference v)⁻¹ * v * A := by
            simp [thirdDifference, outerTransport]
            group
          _ = _ := by simp [hzero hvr]
      let v := B⁻¹ * w * B
      have hvw : rho (foldFree v) = 1 := hv w hw'
      have hfix : shear v = v := by
        simp [v, hb, htw hw']
        group
      have hcomm : Commute A v := by
        have h : A⁻¹ * v * A = v := (htw hvw).symm.trans hfix
        exact Commute.inv_left_iff.mp
          (show Commute A⁻¹ v from mul_inv_eq_iff_eq_mul.mp (by simpa using h))
      have he := kernel_word_commutes a_heisenberg hvw hcomm
      exact (MulAut.conj B⁻¹).injective (by simpa [v, MulAut.conj_apply, mul_assoc] using he)

end Burau4.SingleEntry

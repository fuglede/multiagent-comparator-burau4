import Proofs.MatrixAnisotropyBridge
import Proofs.FoldGenerators
import Proofs.Reduction
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! An integral Laurent matrix model in which simultaneous generator inversion
is conjugation by a coordinate swap. -/
namespace Burau4.NormalizedReflectionFrame

open Matrix LaurentPolynomial

noncomputable section

abbrev F := FreeGroup Bool

private abbrev u : R := T (-1)
private abbrev s : R := LaurentNorm.s
private abbrev p : R := s - 1
private abbrev q : R := 1 - t
private abbrev qb : R := 1 - u

private theorem tu : t*u = 1 := by
  change T 1 * T (-1) = (1 : R)
  rw [← T_add]
  rfl

private theorem ut : u*t = 1 := by rw [mul_comm, tu]

private theorem s_eq : s = t+u := rfl

private theorem qt : q*qb = 2-s := by
  change (1-t)*(1-u) = 2-(t+u)
  linear_combination tu

private theorem plane_identity : p*p + s*qb*q = 1 := by
  rw [mul_assoc s qb q, mul_comm qb q, qt]
  change (s-1)*(s-1)+s*(2-s)=1
  ring

/-- In this frame the Squier form is a multiple of this diagonal matrix. -/
def form : M := Matrix.diagonal ![1,1,s]

local notation "adj" => MatrixAnisotropyBridge.adj LaurentPolynomial.invert.toRingEquiv

private theorem inv_t : invert t = u := by simp [t]
private theorem inv_u : invert u = t := by simp [t]
private theorem inv_s : invert s = s := by simp [LaurentNorm.s, add_comm]
private theorem inv_p : invert p = p := by simp [inv_s]
private theorem inv_q : invert q = qb := by simp [inv_t]
private theorem inv_qb : invert qb = q := by
  change invert (1-u) = 1-t
  rw [map_sub, map_one, inv_u]

private def swapMatrix : M := !![0,1,0;1,0,0;0,0,1]
private def edgeMatrix : M := !![1,0,0;0,p,s*qb;0,q,-p]
private def aMatrix : M := Matrix.diagonal ![-u,-t,1]
private def aiMatrix : M := Matrix.diagonal ![-t,-u,1]

private theorem swapMatrix_mul : swapMatrix * swapMatrix = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private theorem edgeMatrix_mul : edgeMatrix * edgeMatrix = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [edgeMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | exact plane_identity | linear_combination plane_identity | ring

private theorem aMatrix_mul : aMatrix * aiMatrix = 1 := by
  rw [aMatrix, aiMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [tu]

private theorem aiMatrix_mul : aiMatrix * aMatrix = 1 := by
  rw [aMatrix, aiMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [tu]

/-- The first two coordinate axes are swapped. -/
def swap : Mˣ := ⟨swapMatrix, swapMatrix, swapMatrix_mul, swapMatrix_mul⟩
private def edge : Mˣ := ⟨edgeMatrix,edgeMatrix,edgeMatrix_mul,edgeMatrix_mul⟩
private def axis : Mˣ := ⟨aMatrix,aiMatrix,aMatrix_mul,aiMatrix_mul⟩
private def stable : Mˣ := swap * edge

def generator (i : Bool) : Mˣ := if i then stable else axis

def folded : F →* Mˣ := FreeGroup.lift generator

def invertGenerators : F →* F := FreeGroup.lift fun i => (FreeGroup.of i)⁻¹

def odd (w : F) : Mˣ := folded w * swap

theorem swap_square : swap * swap = 1 := Units.ext swapMatrix_mul
private theorem swap_inv : swap⁻¹ = swap := Units.ext rfl
private theorem edge_inv : edge⁻¹ = edge := Units.ext rfl

private theorem swap_axis : swap * axis * swap = axis⁻¹ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [swap, swapMatrix, axis, aMatrix, aiMatrix, Units.val_mul, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.vecMul, dotProduct]

private theorem swap_stable : swap * stable * swap = stable⁻¹ := by
  rw [stable, ← mul_assoc swap swap edge, swap_square, one_mul, _root_.mul_inv_rev,
    edge_inv, swap_inv]

/-- Simultaneous inversion of the two folding generators is conjugation in
the integral frame. -/
theorem folded_invert (w : F) : folded (invertGenerators w) = swap * folded w * swap := by
  have he : folded.comp invertGenerators = (MulAut.conj swap).toMonoidHom.comp folded := by
    apply FreeGroup.ext_hom
    intro i
    change folded (invertGenerators (FreeGroup.of i)) = MulAut.conj swap (folded (FreeGroup.of i))
    simp only [folded, invertGenerators, FreeGroup.lift_apply_of, map_inv, MulAut.conj_apply, swap_inv]
    cases i
    · exact swap_axis.symm
    · exact swap_stable.symm
  simpa [MulAut.conj_apply, swap_inv] using DFunLike.congr_fun he w

/-- The half-turn-completed word has the matrix square of `odd w`. -/
theorem folded_half_turn (w : F) : folded (w * invertGenerators w) = (odd w)^2 := by
  rw [map_mul, folded_invert, odd, pow_two]
  group

private def basis : M := !![1,0,1;0,0,1+t;0,t,t]

private theorem stable_val : stable.val = !![0,p,s*qb;1,0,0;0,q,-p] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [stable, swap, edge, swapMatrix, edgeMatrix,
    Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]

private theorem generator_intertwines (i : Bool) :
    foldMatrix i * basis = basis * (generator i).val := by
  have htu2 : t * u^2 = u := by calc
    _ = (t*u)*u := by ring
    _ = _ := by rw [tu, one_mul]
  have huu : u^2 = T (-2) := by
    change T (-1)^2 = T (-2)
    rw [pow_two, ← T_add]
    rfl
  cases i <;> apply Matrix.ext <;> intro j k <;> fin_cases j <;> fin_cases k <;>
    simp [foldMatrix, basis, generator, axis, aMatrix, stable_val, Matrix.mul_apply,
      Fin.sum_univ_three, s_eq]
  all_goals
    try rw [← huu]
    try simp only [q, qb]
    first | exact htu2 | (solve | ring) | linear_combination tu

private theorem det_basis_ne : basis.det ≠ 0 := by
  have hd : basis.det = -(t*(1+t)) := by simp [basis, Matrix.det_fin_three]; ring
  rw [hd, neg_ne_zero]
  apply mul_ne_zero (by exact (isUnit_T (R := ℤ) 1).ne_zero)
  intro h
  have h' := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  simp [t, eval₂_T] at h'

private theorem basis_left_injective : Function.Injective (fun X : M => basis * X) := by
  intro X Y h
  have e := congrArg (fun Z : M => basis.adjugate * Z) h
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul] at e
  exact smul_right_injective M det_basis_ne e

private theorem basis_right_injective : Function.Injective (fun X : M => X * basis) := by
  intro X Y h
  have e := congrArg (fun Z : M => Z * basis.adjugate) h
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, mul_smul_comm, mul_one] at e
  exact smul_right_injective M det_basis_ne e

/-- The two folding matrix models intertwine even though this change of
basis has nonunit determinant in the Laurent ring. -/
theorem intertwines (w : F) : (rho (foldFree w)).val * basis = basis * (folded w).val := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => rw [rho_foldFree_of, folded, FreeGroup.lift_apply_of]; exact generator_intertwines i
  | inv_of i ih =>
    let X := rho (foldFree (FreeGroup.of i))
    let Y := folded (FreeGroup.of i)
    change X.val * basis = basis * Y.val at ih
    simp only [map_inv]
    change X⁻¹.val * basis = basis * Y⁻¹.val
    have e := congrArg (fun Z : M => X⁻¹.val * Z * Y⁻¹.val) ih
    simpa [← Matrix.mul_assoc, ← Units.val_mul] using e.symm
  | mul x y hx hy =>
    simp only [map_mul, Units.val_mul]
    rw [Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]

theorem rho_eq_one_iff (w : F) : rho (foldFree w) = 1 ↔ folded w = 1 := by
  constructor
  · intro h
    have e := intertwines w
    rw [h, Units.val_one, one_mul] at e
    apply Units.ext
    exact basis_left_injective (e.symm.trans (mul_one _).symm)
  · intro h
    have e := intertwines w
    rw [h, Units.val_one, mul_one] at e
    apply Units.ext
    exact basis_right_injective (e.trans (one_mul _).symm)

private theorem det_axis : axis.val.det = 1 := by
  simp [axis, aMatrix, Matrix.det_diagonal, Fin.prod_univ_three]
  exact tu

private theorem det_swap : swap.val.det = -1 := by simp [swap, swapMatrix, Matrix.det_fin_three]

private theorem det_edge : edge.val.det = -1 := by
  simp [edge, edgeMatrix, Matrix.det_fin_three]
  linear_combination -plane_identity

private theorem folded_det (w : F) : (folded w).val.det = 1 := by
  have he : (Matrix.GeneralLinearGroup.det (n := Fin 3) (R := R)).comp folded = 1 := by
    apply FreeGroup.ext_hom
    intro i
    apply Units.ext
    change (folded (FreeGroup.of i)).val.det = 1
    simp only [folded, FreeGroup.lift_apply_of]
    cases i
    · exact det_axis
    · simp [generator, stable, Units.val_mul, Matrix.det_mul, det_swap, det_edge]
  exact congrArg Units.val (DFunLike.congr_fun he w)

theorem odd_det (w : F) : (odd w).val.det = -1 := by
  simp [odd, Units.val_mul, Matrix.det_mul, folded_det, det_swap]

private theorem axis_isometry : adj axis.val * form * axis.val = form := by
  have hadj : adj axis.val = aiMatrix := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [MatrixAnisotropyBridge.adj, axis, aMatrix, aiMatrix, t]
  have hc : aiMatrix * form = form * aiMatrix := by
    unfold aiMatrix form
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [hadj, hc, Matrix.mul_assoc]
  change form * (aiMatrix * aMatrix) = form
  rw [aiMatrix_mul, mul_one]

private theorem swap_isometry : adj swap.val * form * swap.val = form := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [MatrixAnisotropyBridge.adj, swap, swapMatrix, form, Matrix.mul_apply, Fin.sum_univ_three]

private theorem edge_isometry : adj edge.val * form * edge.val = form := by
  have he : adj edge.val * form = form * edge.val := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [MatrixAnisotropyBridge.adj, edge, edgeMatrix, form, Matrix.mul_apply, Fin.sum_univ_three,
        inv_s, inv_p, inv_q, inv_qb, mul_comm]
  rw [he, Matrix.mul_assoc]
  change form * (edgeMatrix * edgeMatrix) = form
  rw [edgeMatrix_mul, mul_one]

/-- The unit matrices preserving the diagonal Laurent form. -/
def isometries : Subgroup Mˣ where
  carrier := {X | adj X.val*form*X.val = form}
  one_mem' := by simp [MatrixAnisotropyBridge.adj_one]
  mul_mem' {X Y} hx hy := by
    change adj X.val*form*X.val = form at hx
    change adj Y.val*form*Y.val = form at hy
    change adj (X*Y).val*form*(X*Y).val = form
    simp only [Units.val_mul, MatrixAnisotropyBridge.adj_mul]
    calc
      _ = adj Y.val * (adj X.val*form*X.val) * Y.val := by simp [Matrix.mul_assoc]
      _ = form := by rw [hx, hy]
  inv_mem' {X} hx := by
    change adj X.val*form*X.val = form at hx
    change adj X⁻¹.val*form*X⁻¹.val = form
    have he := congrArg (fun Z : M => adj X⁻¹.val * Z * X⁻¹.val) hx
    have hh : adj X⁻¹.val * adj X.val = 1 := by rw [← MatrixAnisotropyBridge.adj_mul, Units.mul_inv, MatrixAnisotropyBridge.adj_one]
    have hi : X.val * X⁻¹.val = 1 := Units.mul_inv X
    calc
      _ = adj X⁻¹.val * (adj X.val * form * X.val) * X⁻¹.val := he.symm
      _ = (adj X⁻¹.val * adj X.val) * form * (X.val * X⁻¹.val) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hh,hi,one_mul,mul_one]

/-- A word in the folding generators preserves the normalized Laurent form. -/
theorem folded_isometry (w : F) : folded w ∈ isometries := by
  induction w using FreeGroup.induction_on with
  | one => exact (map_one folded ▸ isometries.one_mem)
  | of i =>
    simp only [folded, FreeGroup.lift_apply_of]
    cases i
    · exact axis_isometry
    · exact isometries.mul_mem swap_isometry edge_isometry
  | inv_of _ hx => simpa only [map_inv] using isometries.inv_mem hx
  | mul _ _ hx hy => simpa only [map_mul] using isometries.mul_mem hx hy

theorem odd_isometry (w : F) : odd w ∈ isometries :=
  isometries.mul_mem (folded_isometry w) swap_isometry

/-- The edge orientation can be reversed by swapping the first two axes. -/
theorem swap_mem_isometries : swap ∈ isometries := swap_isometry

@[simp] theorem swap_col_zero : swap.val.col 0 = Pi.single 1 1 := by
  funext i
  fin_cases i <;> simp [swap, swapMatrix, Matrix.col]

@[simp] theorem swap_col_one : swap.val.col 1 = Pi.single 0 1 := by
  funext i
  fin_cases i <;> simp [swap, swapMatrix, Matrix.col]

/-- The positive stable letter carries the first reference axis to the second. -/
theorem stable_col_zero : (folded (FreeGroup.of true)).val.col 0 = Pi.single 1 1 := by
  rw [folded, FreeGroup.lift_apply_of]
  change stable.val.col 0 = _
  rw [stable_val]
  funext i
  fin_cases i <;> simp [Matrix.col]

/-- Both stable-letter directions carry the first reference axis to an
orthogonal axis. -/
theorem stable_inv_entry_zero : (folded (FreeGroup.of true))⁻¹.val 0 0 = 0 := by
  rw [folded, FreeGroup.lift_apply_of]
  change stable⁻¹.val 0 0 = 0
  rw [stable, _root_.mul_inv_rev, edge_inv, swap_inv]
  simp [edge, edgeMatrix, swap, swapMatrix, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]

/-- The diagonal generator acts on each of the first two reference axes
by a Laurent unit. -/
theorem axis_cols :
    (folded (FreeGroup.of false)).val.col 0 = (-u) • (Pi.single 0 1 : Fin 3 → R) ∧
    (folded (FreeGroup.of false)).val.col 1 = (-t) • (Pi.single 1 1 : Fin 3 → R) := by
  rw [folded, FreeGroup.lift_apply_of]
  constructor <;> funext i <;> fin_cases i <;>
    simp [generator, axis, aMatrix, Matrix.col]

/-- Specialization of the normalized Laurent matrices at `t = -1`. -/
def atMinus : R →+* ℤ := eval₂ (RingHom.id ℤ) (-1 : ℤˣ)

private def minusFixed : Fin 3 → ℤ := ![1,1,-1]

private def foldedAtMinus : F →* (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  (Matrix.GeneralLinearGroup.map atMinus).comp folded

/-- The signed exponent of the stable generator in a folding word. -/
def stableExponent : F →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i then Multiplicative.ofAdd 1 else 1

private theorem axis_atMinus : foldedAtMinus (FreeGroup.of false) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [foldedAtMinus, folded, generator, axis, aMatrix, atMinus, t, eval₂_T, Matrix.one_apply]

private theorem stable_atMinus :
    (foldedAtMinus (FreeGroup.of true)).val = !![0, -3, -4; 1, 0, 0; 0, 2, 3] := by
  apply Matrix.ext
  intro i j
  change ((folded (FreeGroup.of true)).val.map atMinus) i j = _
  rw [folded, FreeGroup.lift_apply_of]
  change (stable.val.map atMinus) i j = _
  rw [stable_val]
  fin_cases i <;> fin_cases j <;> norm_num [atMinus, t, LaurentNorm.s, eval₂_T]

private theorem foldedAtMinus_eq_pow (w : F) :
    foldedAtMinus w = foldedAtMinus (FreeGroup.of true) ^ (stableExponent w).toAdd := by
  let powHom : Multiplicative ℤ →* (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
    { toFun := fun n => foldedAtMinus (FreeGroup.of true) ^ n.toAdd
      map_one' := zpow_zero _
      map_mul' := fun m n => zpow_add _ m.toAdd n.toAdd }
  have h : foldedAtMinus = powHom.comp stableExponent := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [powHom, stableExponent, axis_atMinus]
  exact DFunLike.congr_fun h w

private def heightAxis (n : ℤ) : Fin 3 → ℤ := ![1-n^2, 2*n-n^2, n^2-n]

private theorem pow_heightAxis (n : ℤ) :
    (foldedAtMinus (FreeGroup.of true) ^ n).val *ᵥ Pi.single 0 1 = heightAxis n := by
  let X := foldedAtMinus (FreeGroup.of true)
  change (X ^ n).val *ᵥ Pi.single 0 1 = heightAxis n
  have up (m : ℤ) : X.val *ᵥ heightAxis m = heightAxis (m + 1) := by
    dsimp only [X]
    rw [stable_atMinus]
    funext i
    fin_cases i <;> simp [heightAxis, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have down (m : ℤ) : X⁻¹.val *ᵥ heightAxis m = heightAxis (m - 1) := by
    have e := congrArg (fun v => X⁻¹.val *ᵥ v) (up (m - 1))
    simpa [mulVec_mulVec, Units.inv_mul] using e.symm
  induction n using Int.induction_on with
  | zero =>
    simp only [zpow_zero, Units.val_one, Matrix.one_mulVec]
    funext i
    fin_cases i <;> norm_num [heightAxis, Pi.single_apply]
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + n by omega, zpow_add, zpow_one, Units.val_mul,
      ← Matrix.mulVec_mulVec, ih, up]
    congr 1
    omega
  | pred n ih =>
    rw [show -((n : ℤ)) - 1 = -1 + -((n : ℤ)) by ring,
      zpow_add, zpow_neg_one, Units.val_mul, ← Matrix.mulVec_mulVec, ih, down]
    congr 1
    omega

/-- At `t = -1` the first column depends only on the signed stable
exponent. In particular its first entry is `1 - n²`. -/
theorem first_col_atMinus (w : F) :
    (fun i => atMinus ((folded w).val i 0)) =
      ![1-(stableExponent w).toAdd^2, 2*(stableExponent w).toAdd-(stableExponent w).toAdd^2,
        (stableExponent w).toAdd^2-(stableExponent w).toAdd] := by
  change (foldedAtMinus w).val.col 0 = heightAxis (stableExponent w).toAdd
  rw [foldedAtMinus_eq_pow, ← Matrix.mulVec_single_one, pow_heightAxis]

private theorem foldedAtMinus_fixes (w : F) : (foldedAtMinus w).val *ᵥ minusFixed = minusFixed := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    change (folded (FreeGroup.of i)).val.map atMinus *ᵥ minusFixed = minusFixed
    rw [folded, FreeGroup.lift_apply_of]
    cases i <;> funext j <;> fin_cases j <;>
      norm_num [generator, axis, aMatrix, stable_val, minusFixed, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, atMinus, t, LaurentNorm.s, eval₂_T]
  | inv_of i hi =>
    rw [map_inv]
    let G := foldedAtMinus (FreeGroup.of i)
    have he := congrArg (fun v => G⁻¹.val *ᵥ v) hi
    simpa [G, Matrix.mulVec_mulVec, Units.inv_mul] using he.symm
  | mul x y hx hy =>
    simp only [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hy, hx]

private theorem swapAtMinus_fixes : swap.val.map atMinus *ᵥ minusFixed = minusFixed := by
  funext i
  fin_cases i <;> norm_num [swap, swapMatrix, minusFixed, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- At `t = -1` the odd matrix fixes a nonzero vector, so it cannot be the
negative identity. -/
theorem odd_ne_neg_one (w : F) : (odd w).val ≠ -1 := by
  intro h
  have he : (odd w).val.map atMinus *ᵥ minusFixed = minusFixed := by
    change ((Matrix.GeneralLinearGroup.map atMinus) (odd w)).val *ᵥ minusFixed = minusFixed
    rw [odd, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec]
    change (foldedAtMinus w).val *ᵥ (swap.val.map atMinus *ᵥ minusFixed) = minusFixed
    rw [swapAtMinus_fixes, foldedAtMinus_fixes]
  rw [h] at he
  have e := congrFun he (0 : Fin 3)
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, minusFixed, Matrix.one_apply] at e

private theorem s_ne : s ≠ 0 := by
  intro h
  have e := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  norm_num [LaurentNorm.s, eval₂_T] at e

private theorem adj_trace (X : M) : (adj X).trace = invert X.trace := by
  simp [Matrix.trace, MatrixAnisotropyBridge.adj, map_sum]

/-- The trace of the inverse of an isometry is the Laurent conjugate of the
trace. Diagonal comparison suffices because the form is diagonal. -/
theorem trace_inv_eq (X : Mˣ) (hx : X ∈ isometries) :
    X⁻¹.val.trace = invert X.val.trace := by
  have h : adj X.val * form = form * X⁻¹.val := by
    change adj X.val * form * X.val = form at hx
    calc
      _ = ((adj X.val * form) * X.val) * X⁻¹.val := by
        rw [Matrix.mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [hx]
  have hdiag (i : Fin 3) : X⁻¹.val i i = adj X.val i i := by
    have e := congrArg (fun Z : M => Z i i) h
    have hn : (![1,1,s] : Fin 3 → R) i ≠ 0 := by
      fin_cases i <;> simp [s_ne]
    apply mul_right_cancel₀ hn
    simpa [form, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] using e.symm
  rw [← adj_trace]
  simp only [Matrix.trace, Matrix.diag, hdiag]

end
end Burau4.NormalizedReflectionFrame

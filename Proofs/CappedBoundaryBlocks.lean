import Proofs.CappedBoundaryDeletions
import Proofs.MatrixAnisotropyBridge
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination

/-! The two complementary pairs of capped pushes preserve adjacent coordinate
planes. The matrix obstruction below uses the two free deletions. -/
namespace Burau4.CappedBoundaryPush

open LaurentPolynomial Matrix Gen

noncomputable section

/-- The coordinate line and complementary coordinate plane are both preserved. -/
def separates (i : Fin 3) (A : M) : Prop :=
  ∀ j, j ≠ i → A i j = 0 ∧ A j i = 0

private theorem separate_mul {i : Fin 3} {A B : M} (hA : separates i A)
    (hB : separates i B) : separates i (A * B) := by
  intro j hji
  constructor
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [(hB j hji).1]
    · intro k _ hki
      simp [(hA k hki).1]
    · simp
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [(hA j hji).2]
    · intro k _ hki
      simp [(hB k hki).2]
    · simp

private theorem separate_inv {i : Fin 3} {A : Mˣ} (hA : separates i A.val) :
    separates i A⁻¹.val := by
  let P : M := Matrix.diagonal (Pi.single i 1)
  have commuteP (C : M) : separates i C ↔ C * P = P * C := by
    constructor
    · intro h
      apply Matrix.ext
      intro j k
      by_cases hj : j = i
      · subst j
        by_cases hk : k = i
        · simp [P, Matrix.mul_diagonal, Matrix.diagonal_mul, hk]
        · simp [P, Matrix.mul_diagonal, Matrix.diagonal_mul, hk, (h k hk).1]
      · by_cases hk : k = i
        · subst k
          simp [P, Matrix.mul_diagonal, Matrix.diagonal_mul, hj, (h j hj).2]
        · simp [P, Matrix.mul_diagonal, Matrix.diagonal_mul, hj, hk]
    · intro h j hj
      have hrow := congrArg (fun C : M => C i j) h
      have hcol := congrArg (fun C : M => C j i) h
      simpa [P, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.single_apply, hj] using
        And.intro hrow.symm hcol
  apply (commuteP _).mpr
  have h := congrArg (fun C : M => A⁻¹.val * C * A⁻¹.val) ((commuteP _).mp hA)
  simpa [← Matrix.mul_assoc, ← Units.val_mul] using h.symm

private def separating (i : Fin 3) : Subgroup Mˣ where
  carrier := {A | separates i A.val}
  one_mem' := fun j h => by simp [Matrix.one_apply_ne, h, Ne.symm h]
  mul_mem' := separate_mul
  inv_mem' := separate_inv

private abbrev s : R := LaurentNorm.s
private abbrev u : R := T (-1)
private abbrev adj : M → M := MatrixAnisotropyBridge.adj LaurentPolynomial.invert.toRingEquiv
/-- The Laurent Hermitian form in the adjacent-plane frame. -/
def blockForm : M := Matrix.diagonal ![1, s, 1]

private theorem separate_norm {i : Fin 3} {A : M} (hA : separates i A)
    (hiso : adj A * blockForm * A = blockForm) (hi : i ≠ 1) : invert (A i i) * A i i = 1 := by
  have h := congrArg (fun C : M => C i i) hiso
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h
  · fin_cases i
    · simpa [blockForm, Matrix.mul_diagonal, MatrixAnisotropyBridge.adj] using h
    · exact (hi rfl).elim
    · simpa [blockForm, Matrix.mul_diagonal, MatrixAnisotropyBridge.adj] using h
  · intro j _ hji
    simp [(hA j hji).2]
  · simp

private theorem middle_diagonal_ne {B : M} (hB : separates 2 B)
    (hiso : adj B * blockForm * B = blockForm) (h01 : B 0 1 ≠ 0) : B 1 1 ≠ B 2 2 := by
  intro h
  have hn := separate_norm hB hiso (by decide)
  have e := congrArg (fun C : M => C 1 1) hiso
  simp [blockForm, Matrix.mul_apply, Fin.sum_univ_three,
    MatrixAnisotropyBridge.adj, (hB 1 (by decide)).1] at e
  have e' : invert (B 0 1) * B 0 1 = 0 := by
    rw [h] at e
    linear_combination e - LaurentNorm.s * hn
  exact (mul_ne_zero (fun hz => h01 (invert.injective (hz.trans (map_zero invert).symm))) h01) e'

/-- Adjacent plane blocks with nonzero cross entries cannot commute. -/
theorem adjacent_blocks_do_not_commute (A B : M)
    (hA : separates 0 A) (hB : separates 2 B) (hA12 : A 1 2 ≠ 0) (hB01 : B 0 1 ≠ 0) :
    ¬ Commute A B := by
  intro h
  have e := congrArg (fun C : M => C 0 2) h.eq
  simp [Matrix.mul_apply, Fin.sum_univ_three, (hA 1 (by decide)).1,
    (hA 2 (by decide)).1, (hB 0 (by decide)).2] at e
  rcases e with e | e
  · exact hB01 e
  · exact hA12 e

/-- A six-block alternating product with both deletion products equal to
one cannot be one when the three cross entries in its middle are nonzero. -/
theorem adjacent_blocks_six_ne_one (A₁ A₂ A₃ B₁ B₂ B₃ : Mˣ)
    (hB₁ : separates 2 B₁.val) (hB₂ : separates 2 B₂.val)
    (hu₁ : adj B₁.val * blockForm * B₁.val = blockForm)
    (hu₂ : adj B₂.val * blockForm * B₂.val = blockForm)
    (ha : A₁ * A₂ * A₃ = 1) (hb : B₁ * B₂ * B₃ = 1)
    (ha₁ : A₁.val 2 0 = 0) (ha₂ : A₂.val 0 2 = 0)
    (ha₁' : A₁.val 2 1 ≠ 0) (ha₂' : A₂.val 1 2 ≠ 0) (hb₁ : B₁.val 0 1 ≠ 0) :
    A₁ * B₁ * A₂ * B₂ * A₃ * B₃ ≠ 1 := by
  intro h
  have eq : A₁ * B₁ * A₂ * B₂ = B₁ * B₂ * (A₁ * A₂) := by
    have ha' : A₃ * (A₁ * A₂) = 1 := (mul_eq_one_iff_eq_inv.mp ha ▸ mul_inv_cancel A₃)
    have hb' : B₃ * (B₁ * B₂) = 1 := (mul_eq_one_iff_eq_inv.mp hb ▸ mul_inv_cancel B₃)
    calc
      _ = (A₁ * B₁ * A₂ * B₂) * (A₃ * (B₃ * (B₁ * B₂)) * (A₁ * A₂)) := by
        rw [hb', mul_one, ha', mul_one]
      _ = (A₁ * B₁ * A₂ * B₂ * A₃ * B₃) * (B₁ * B₂) * (A₁ * A₂) := by group
      _ = _ := by rw [h, one_mul]
  have e := congrArg (fun C : Mˣ => C.val 2 2) eq
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three] at e
  simp only [ha₁, ha₂, (hB₁ 0 (by decide)).1, (hB₁ 0 (by decide)).2,
    (hB₁ 1 (by decide)).1, (hB₁ 1 (by decide)).2,
    (hB₂ 0 (by decide)).1, (hB₂ 0 (by decide)).2,
    (hB₂ 1 (by decide)).1, (hB₂ 1 (by decide)).2, mul_zero, zero_mul, add_zero, zero_add] at e
  have hn : B₂.val 2 2 ≠ 0 := by
    intro hz
    simpa [hz] using separate_norm hB₂ hu₂ (by decide)
  have hm : B₁.val 1 1 - B₁.val 2 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (mul_ne_zero ha₁' ha₂') hn)
    linear_combination e
  exact middle_diagonal_ne hB₁ hu₁ hb₁ (sub_eq_zero.mp hm)

private abbrev q : R := 1 - t
private abbrev h : R := t^2 - t + 1
private abbrev j : R := t^2 + 1

/-- A frame with the (e_3,e_1) axes at the ends. -/
def blockFrame : M := !![0, 1, 1; 0, 1+t, 0; 1, t, 0]

/-- The three push matrices in `blockFrame`. -/
def blockMatrix (i : Fin 3) : M :=
  ![!![t^3, 0, 0; 0, t*h, t*q; 0, j*q, h],
    !![t^3, 0, 0; 0, t*h, -q; 0, -(t*j*q), h],
    !![h, -(j*q), 0; -(t*q), t*h, 0; 0, 0, t^3]] i

private theorem blockMatrix_det (i : Fin 3) : (blockMatrix i).det = t^6 := by
  fin_cases i <;> simp [blockMatrix, Matrix.det_fin_three] <;> ring

private def blockUnit (i : Fin 3) : Mˣ := Matrix.GeneralLinearGroup.mk'' (blockMatrix i) (by
  rw [blockMatrix_det]
  exact ((isUnit_T (R := ℤ) 1).pow 6))

private theorem blockUnit_val (i : Fin 3) : (blockUnit i).val = blockMatrix i := rfl

private theorem generator_intertwines (i : Fin 3) :
    (rho (tripleTwist i)).val * blockFrame = blockFrame * blockMatrix i := by
  let P := rho (bridge i)
  have he : Function.Injective (fun C : M => P.val * C) := by
    intro A B hab
    have hab' := congrArg (fun C : M => P⁻¹.val * C) hab
    simpa [← Matrix.mul_assoc, ← Units.val_mul] using hab'
  apply he
  rw [tripleTwist_eq_conjugate]
  simp only [map_mul, map_inv, Units.val_mul, ← Matrix.mul_assoc]
  change (P.val * P⁻¹.val) * ((rho ((sigma s1 * sigma s2)^3)).val) * P.val * blockFrame =
    P.val * blockFrame * blockMatrix i
  rw [Units.mul_inv, one_mul]
  fin_cases i <;> apply Matrix.ext <;> intro r c <;> fin_cases r <;> fin_cases c <;>
    simp [P, bridge, blockFrame, blockMatrix, genMatrix, pow_succ, Matrix.mul_apply,
      Fin.sum_univ_three, Units.val_mul] <;> ring

/-- The push homomorphism in the adjacent-plane frame. -/
def blocked : FreeGroup (Fin 3) →* Mˣ := FreeGroup.lift blockUnit

theorem blocked_intertwines (w : FreeGroup (Fin 3)) :
    (rho (pushFree w)).val * blockFrame = blockFrame * (blocked w).val := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    simpa only [pushFree, blocked, FreeGroup.lift_apply_of, blockUnit_val] using generator_intertwines i
  | inv_of i ih =>
    let A := rho (pushFree (FreeGroup.of i))
    let B := blocked (FreeGroup.of i)
    change A.val * blockFrame = blockFrame * B.val at ih
    simp only [map_inv]
    change A⁻¹.val * blockFrame = blockFrame * B⁻¹.val
    have e := congrArg (fun C : M => A⁻¹.val * C * B⁻¹.val) ih
    simpa [← Matrix.mul_assoc, ← Units.val_mul] using e.symm
  | mul x y hx hy =>
    simp only [map_mul, Units.val_mul]
    rw [Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]

theorem blocked_eq_one_of_rho_eq_one {w : FreeGroup (Fin 3)}
    (hw : rho (pushFree w) = 1) : blocked w = 1 := by
  have hd : blockFrame.det ≠ 0 := by
    intro hz
    have e := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) hz
    simp [blockFrame, Matrix.det_fin_three, t, eval₂_T] at e
  have e := blocked_intertwines w
  rw [hw, Units.val_one, one_mul] at e
  apply Units.ext
  have ee := congrArg (fun C : M => blockFrame.adjugate * C) e
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul] at ee
  exact (smul_right_injective M hd ee.symm).trans rfl

local notation "x" => (FreeGroup.of (0 : Fin 3))
local notation "y" => (FreeGroup.of (1 : Fin 3))
local notation "z" => (FreeGroup.of (2 : Fin 3))

theorem blocked_xy_diagonal : (blocked (x * y)).val = Matrix.diagonal ![t^6, t^4, t^2] := by
  simp only [blocked, map_mul, FreeGroup.lift_apply_of, Units.val_mul]
  change blockMatrix 0 * blockMatrix 1 = _
  apply Matrix.ext
  intro r c
  fin_cases r <;> fin_cases c <;> simp [blockMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def Isometry (A : M) : Prop := adj A * blockForm * A = blockForm

private theorem isometry_mul {A B : M} (ha : Isometry A) (hb : Isometry B) : Isometry (A * B) := by
  unfold Isometry at *
  rw [show adj (A * B) = adj B * adj A from
    MatrixAnisotropyBridge.adj_mul LaurentPolynomial.invert.toRingEquiv A B]
  calc
    _ = adj B * (adj A * blockForm * A) * B := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha, hb]

private theorem isometry_inv {A : Mˣ} (ha : Isometry A.val) : Isometry A⁻¹.val := by
  have hz := congrArg (fun C : M => adj A⁻¹.val * C * A⁻¹.val) ha
  change adj A⁻¹.val * (adj A.val * blockForm * A.val) * A⁻¹.val = _ at hz
  have hh : adj A⁻¹.val * adj A.val = 1 := by
    rw [← MatrixAnisotropyBridge.adj_mul, Units.mul_inv, MatrixAnisotropyBridge.adj_one]
  change adj A⁻¹.val * blockForm * A⁻¹.val = blockForm
  calc
    _ = adj A⁻¹.val * (adj A.val * blockForm * A.val) * A⁻¹.val := hz.symm
    _ = (adj A⁻¹.val * adj A.val) * blockForm * (A.val * A⁻¹.val) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hh, Units.mul_inv, one_mul, mul_one]

private theorem tu : t * u = 1 := by
  change T 1 * T (-1) = (1 : R)
  rw [← T_add]
  rfl

private abbrev p : R := s - 1
private abbrev qb : R := 1 - u

private theorem t_p : t*p = h := by
  change t*(t+u-1) = t^2-t+1
  linear_combination tu

private theorem t_s : t*s = j := by
  change t*(t+u) = t^2+1
  linear_combination tu

private theorem t_qb : t*qb = -q := by linear_combination -tu

private theorem T_two : (T 2 : R) = t^2 := by norm_num [t, T_pow]
private theorem T_three : (T 3 : R) = t^3 := by norm_num [t, T_pow]

private theorem invert_s : invert s = s := by simp [LaurentNorm.s, add_comm]
private theorem invert_q : invert q = qb := by simp [t]
private theorem invert_qb : invert qb = q := by simp [t]

private def core (b : R) : M := !![1, 0, 0; 0, p, b; 0, -(s * invert b), p]

private theorem core_isometry (b : R) (hb : invert b * b = q * qb) : Isometry (core b) := by
  have hq : q * qb = 2 - s := by
    change (1 - t) * (1 - u) = 2 - (t + u)
    linear_combination tu
  have hn : p * p + s * (invert b * b) = 1 := by
    rw [hb, hq]
    ring
  have hp : invert p = p := by simp [invert_s]
  have hbb : invert (invert b) = b := involutive_invert b
  unfold Isometry
  apply Matrix.ext
  intro r c
  fin_cases r <;> fin_cases c <;>
    simp [core, blockForm, MatrixAnisotropyBridge.adj, Matrix.mul_apply, Fin.sum_univ_three,
      hp, hbb, invert_s] <;> first | (solve | ring) | (solve | linear_combination hn) |
      linear_combination s * hn

private def degreeDiagonal : M := Matrix.diagonal ![T 3, T 2, T 1]

private theorem degreeDiagonal_isometry : Isometry degreeDiagonal := by
  have hs : (T (-2) : R) * s * T 2 = s := by
    calc
      _ = s * (T (-2) * T 2) := by ring
      _ = _ := by rw [← T_add]; norm_num
  have he : adj degreeDiagonal = Matrix.diagonal ![T (-3), T (-2), T (-1)] := by
    apply Matrix.ext
    intro r c
    fin_cases r <;> fin_cases c <;> simp [degreeDiagonal, MatrixAnisotropyBridge.adj]
  unfold Isometry
  rw [he, degreeDiagonal, blockForm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · change T (-3) * 1 * T 3 = (1 : R)
    rw [mul_one, ← T_add]
    rfl
  · exact hs
  · change T (-1) * 1 * T 1 = (1 : R)
    rw [mul_one, ← T_add]
    rfl

private theorem blockMatrix_zero_factor : blockMatrix 0 = degreeDiagonal * core (-qb) := by
  apply Matrix.ext
  intro r c
  fin_cases r <;> fin_cases c <;>
    simp [blockMatrix, degreeDiagonal, core, Matrix.diagonal_mul, T_two, T_three,
      show (T 1 : R) = t from rfl, pow_two] <;>
    first | exact t_p.symm | (solve | linear_combination -t*t_p) |
      (solve | linear_combination t*t_qb) | linear_combination -q*t_s

private theorem blockMatrix_one_factor : blockMatrix 1 = degreeDiagonal * core (u*qb) := by
  have hu : invert u = t := by simp [t]
  apply Matrix.ext
  intro r c
  fin_cases r <;> fin_cases c <;>
    simp [blockMatrix, degreeDiagonal, core, Matrix.diagonal_mul, T_two, T_three, invert_qb, hu,
      show (T 1 : R) = t from rfl, pow_two] <;>
    first | exact t_p.symm | (solve | linear_combination -t*t_p) |
      (solve | linear_combination -t_qb - t*qb*tu) | linear_combination -t*q*t_s

private def mirror : M := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

private theorem mirror_isometry : Isometry mirror := by
  unfold Isometry
  apply Matrix.ext
  intro r c
  fin_cases r <;> fin_cases c <;>
    simp [mirror, blockForm, MatrixAnisotropyBridge.adj, Matrix.mul_apply, Fin.sum_univ_three]

private theorem mirror_zero : mirror * blockMatrix 0 * mirror = blockMatrix 2 := by
  apply Matrix.ext
  intro r c
  fin_cases r <;> fin_cases c <;>
    simp [mirror, blockMatrix, Matrix.mul_apply, Fin.sum_univ_three]

private theorem blockMatrix_zero_isometry : Isometry (blockMatrix 0) := by
  rw [blockMatrix_zero_factor]
  apply isometry_mul degreeDiagonal_isometry (core_isometry _ ?_)
  simp only [map_neg, invert_qb, neg_mul_neg]

private theorem blockMatrix_isometry (i : Fin 3) : Isometry (blockMatrix i) := by
  fin_cases i
  · exact blockMatrix_zero_isometry
  · change Isometry (blockMatrix 1)
    rw [blockMatrix_one_factor]
    apply isometry_mul degreeDiagonal_isometry (core_isometry _ ?_)
    simp only [map_mul, invert_qb, show invert u = t from by simp [t]]
    linear_combination q * qb * tu
  · change Isometry (blockMatrix 2)
    rw [← mirror_zero]
    exact isometry_mul (isometry_mul mirror_isometry blockMatrix_zero_isometry) mirror_isometry

/-- Every capped push preserves the diagonal Laurent form in the block frame. -/
theorem blocked_isometry (w : FreeGroup (Fin 3)) : adj (blocked w).val * blockForm * (blocked w).val =
    blockForm := by
  change Isometry (blocked w).val
  induction w using FreeGroup.induction_on with
  | one => simp [Isometry, MatrixAnisotropyBridge.adj_one]
  | of i => simpa only [blocked, FreeGroup.lift_apply_of, blockUnit_val] using blockMatrix_isometry i
  | inv_of i ih => exact map_inv blocked (FreeGroup.of i) ▸ isometry_inv ih
  | mul a b ha hb => simpa only [map_mul, Units.val_mul] using isometry_mul ha hb

/-- The subgroup on the first pair of peripheral generators. -/
def leftFactor : Subgroup (FreeGroup (Fin 3)) := Subgroup.closure {x, y}

/-- The subgroup on the shared product and the third peripheral generator. -/
def rightFactor : Subgroup (FreeGroup (Fin 3)) := Subgroup.closure {x * y, z}

theorem blocked_separates_left {w : FreeGroup (Fin 3)} (hw : w ∈ leftFactor) :
    separates 0 (blocked w).val := by
  change blocked w ∈ separating 0
  have h : leftFactor ≤ (separating 0).comap blocked := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl <;>
      (change separates 0 (blocked _).val; intro j hj; fin_cases j <;>
        simp [blocked, blockUnit_val, blockMatrix] at hj ⊢)
  exact h hw

theorem blocked_separates_right {w : FreeGroup (Fin 3)} (hw : w ∈ rightFactor) :
    separates 2 (blocked w).val := by
  change blocked w ∈ separating 2
  have h : rightFactor ≤ (separating 2).comap blocked := by
    apply (Subgroup.closure_le _).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · change separates 2 (blocked (x * y)).val
      rw [blocked_xy_diagonal]
      intro j hj
      simp [Matrix.diagonal_apply_ne _ hj, Matrix.diagonal_apply_ne _ hj.symm]
    · change separates 2 (blocked z).val
      intro j hj
      fin_cases j <;> simp [blocked, blockUnit_val, blockMatrix] at hj ⊢
  exact h hw

/-- In the two factor subgroups, six alternating blocks with trivial
blockwise deletions and the displayed nonzero entries survive `rho`. -/
theorem rho_six_blocks_ne_one (a₁ a₂ a₃ b₁ b₂ b₃ : FreeGroup (Fin 3))
    (ha₁ : a₁ ∈ leftFactor) (ha₂ : a₂ ∈ leftFactor)
    (hb₁ : b₁ ∈ rightFactor) (hb₂ : b₂ ∈ rightFactor)
    (ha : a₁ * a₂ * a₃ = 1) (hb : b₁ * b₂ * b₃ = 1)
    (ha₁' : (blocked a₁).val 2 1 ≠ 0) (ha₂' : (blocked a₂).val 1 2 ≠ 0)
    (hb₁' : (blocked b₁).val 0 1 ≠ 0) :
    rho (pushFree (a₁ * b₁ * a₂ * b₂ * a₃ * b₃)) ≠ 1 := by
  intro h
  have e := blocked_eq_one_of_rho_eq_one h
  simp only [map_mul] at e
  refine adjacent_blocks_six_ne_one _ _ _ _ _ _ (blocked_separates_right hb₁)
    (blocked_separates_right hb₂) (blocked_isometry _) (blocked_isometry _) ?_ ?_
    ((blocked_separates_left ha₁) 2 (by decide)).2
    ((blocked_separates_left ha₂) 2 (by decide)).1 ha₁' ha₂' hb₁' e
  · simpa only [map_mul, map_one] using congrArg blocked ha
  · simpa only [map_mul, map_one] using congrArg blocked hb

end
end Burau4.CappedBoundaryPush

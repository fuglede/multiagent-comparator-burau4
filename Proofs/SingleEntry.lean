import Proofs.FoldKernel
import Proofs.Heisenberg
import Proofs.Reduction
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A single Laurent entry can trigger a kernel commutator.
The scaled Squier form argument adapts the companion Centralizer module. -/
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

/-- The twist around the first three punctures. -/
def diskTwist : Braid := (sigma s2 * sigma s1) ^ 3

/-- Commute the disk twist with the transported first half-twist. -/
def candidate (w : Braid) : Braid := ⁅diskTwist, w * sigma s1 * w⁻¹⁆

private noncomputable def firstAxis : M := !![1, 0, 0; 0, 0, 0; 0, 0, 0]

private noncomputable def band : M :=
  !![0, 0, 1; 0, 0, 1 + t; 0, 0, 1 + t + t^2]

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
  have middle : form * band = !![0, 0, 0; 0, 0, 0; 0, 0, -(1 + t)*(1 + t^2)] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [band, form, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have right : firstAxis * adj X * (form * band) = 0 := by
    rw [middle]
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
  have inv_relation : form * (rho w)⁻¹.val = adj X * form := by
    calc
      _ = (adj X * form * X) * (rho w)⁻¹.val :=
        congrArg (fun Y : M => Y * (rho w)⁻¹.val) (preserves_form w).symm
      _ = _ := by rw [Matrix.mul_assoc (adj X * form), Units.mul_inv, mul_one]
  have transport : (rho (w * sigma s1 * w⁻¹)).val = 1 + H := by
    simp only [map_mul, map_inv, Units.val_mul, rho_sigma, first_form]
    rw [mul_add, mul_one, add_mul, Units.mul_inv, ← Matrix.mul_assoc X firstAxis form,
      Matrix.mul_assoc (X * firstAxis), inv_relation, ← Matrix.mul_assoc]
  have h₀ : band * H = 0 := (killed_products X hz).1
  have h₁ : H * band = 0 := (killed_products X hz).2
  rw [candidate, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  apply Units.ext
  simp only [Units.val_mul, disk_form, transport, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, h₀, h₁, smul_zero, add_zero, smul_add]
  abel

local notation "S" => sigma s1
local notation "T" => sigma s2
local notation "A" => FreeGroup.of false
local notation "B" => FreeGroup.of true

private def shear : FreeGroup Bool →* FreeGroup Bool :=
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

private def peripheral : FreeGroup Bool := B⁻¹ * A * B * A⁻¹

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

private theorem peripheral_heisenberg : heisenbergQuotient peripheral ≠ 1 := by
  intro h
  have hc := congrArg Heisenberg.area h
  simp [heisenbergQuotient, peripheral, Heisenberg.step] at hc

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

end Burau4.SingleEntry

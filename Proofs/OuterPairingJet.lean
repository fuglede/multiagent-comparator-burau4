import Proofs.OrbitTurnHeight
import Proofs.Heisenberg

/-! First-order normalized pairings at the negative unit. -/
namespace Burau4.OuterPairingJet

open Matrix LaurentPolynomial
open NormalizedReflectionFrame (atMinus folded stableExponent)

noncomputable section

private abbrev F := FreeGroup Bool
private abbrev a : F := FreeGroup.of false
private abbrev b : F := FreeGroup.of true
private abbrev D := DualNumber ℤ
private abbrev J := Matrix (Fin 3) (Fin 3) D
private abbrev Z := Matrix (Fin 3) (Fin 3) ℤ
private abbrev ev := Heisenberg.evalJet

private def fstHom : D →+* ℤ := (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toRingHom
private def base (X : J) : Z := fstHom.mapMatrix X
private def tangent (X : J) : Z := fun i j => (X i j).snd

private def jet : F →* Jˣ := (Matrix.GeneralLinearGroup.map ev).comp folded

private theorem fst_ev (x : R) : (ev x).fst = atMinus x := by
  change fstHom (ev x) = _
  have hu : (Units.map fstHom.toMonoidHom) Heisenberg.parameter = (-1 : ℤˣ) := by
    apply Units.ext
    rfl
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | C_mul_T n c =>
    simp only [Heisenberg.evalJet, atMinus, map_mul, eval₂_C, eval₂_T, RingHom.id_apply]
    have hpow := congrArg Units.val (map_zpow (Units.map fstHom.toMonoidHom) Heisenberg.parameter n)
    rw [hu] at hpow
    change fstHom (Heisenberg.parameter ^ n).val = ((-1 : ℤˣ) ^ n).val at hpow
    rw [hpow]
    exact congrArg (fun z : ℤ => z * ((-1 : ℤˣ)^n).val) (map_intCast fstHom c)

private theorem base_jet_entry (w : F) (i j : Fin 3) :
    base (jet w).val i j = atMinus ((folded w).val i j) :=
  fst_ev _

private theorem base_mul (X Y : J) : base (X * Y) = base X * base Y := map_mul _ _ _
private theorem base_sub (X Y : J) : base (X - Y) = base X - base Y := map_sub _ _ _
private theorem base_one : base (1 : J) = 1 := map_one _

private theorem tangent_mul (X Y : J) :
    tangent (X * Y) = base X * tangent Y + tangent X * base Y := by
  apply Matrix.ext
  intro i j
  simp [tangent, base, fstHom, Matrix.mul_apply, Fin.sum_univ_three, TrivSqZeroExt.snd_mul]
  ring

private theorem tangent_sub (X Y : J) : tangent (X - Y) = tangent X - tangent Y := by
  ext i j
  rfl

private theorem tangent_one : tangent (1 : J) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [tangent, Matrix.one_apply, h]

private def dual (x y : ℤ) : D := (x,y)

@[simp] private theorem dual_mul (x y x' y' : ℤ) :
    dual x y * dual x' y' = dual (x*x') (x*y'+y*x') := rfl

private def shiftHom : Multiplicative ℤ →* J where
  toFun m := Matrix.diagonal ![dual 1 m.toAdd, dual 1 (-m.toAdd), 1]
  map_one' := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> rfl
  map_mul' m n := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i
    · change dual 1 (m.toAdd+n.toAdd) = dual 1 m.toAdd * dual 1 n.toAdd
      simp [add_comm]
    · change dual 1 (-(m.toAdd+n.toAdd)) = dual 1 (-m.toAdd) * dual 1 (-n.toAdd)
      simp
    · change (1 : D) = 1*1
      simp

private theorem jet_a : jet a = shiftHom.toHomUnits (Multiplicative.ofAdd 1) := by
  apply Units.ext
  change (folded a).val.map ev = shiftHom (Multiplicative.ofAdd 1)
  rw [folded, FreeGroup.lift_apply_of]
  change (Matrix.diagonal ![-T (-1),-t,1] : M).map ev = _
  have ht : ev t = dual (-1) 1 := by
    change (eval₂ (Int.castRingHom D) Heisenberg.parameter) (T 1) = _
    rw [eval₂_T, zpow_one]
    rfl
  have hu : ev (T (-1)) = dual (-1) (-1) := by
    change (eval₂ (Int.castRingHom D) Heisenberg.parameter) (T (-1)) = _
    rw [eval₂_T, zpow_neg_one]
    rfl
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [shiftHom, ht, hu, Matrix.map_apply, dual] <;> rfl

private theorem jet_a_power (m : ℤ) :
    (jet (a^m)).val = shiftHom (Multiplicative.ofAdd m) := by
  rw [map_zpow, jet_a, ← map_zpow]
  have h : (Multiplicative.ofAdd (1 : ℤ))^m = Multiplicative.ofAdd m := by
    apply Multiplicative.toAdd.injective
    simp
  rw [h]
  rfl

private theorem base_jet_a_power (m : ℤ) : base (jet (a^m)).val = 1 := by
  rw [jet_a_power]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [base, fstHom, shiftHom, dual] <;> rfl

private def axisDerivative : Z := Matrix.diagonal ![1,-1,0]

private theorem tangent_jet_a_power (m : ℤ) :
    tangent (jet (a^m)).val = m • axisDerivative := by
  rw [jet_a_power]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [tangent, axisDerivative, shiftHom, dual, Matrix.smul_apply]

private def heightMatrix (h : ℤ) : Z := base (jet (b ^ h)).val

private theorem heightMatrix_mul (h k : ℤ) :
    heightMatrix h * heightMatrix k = heightMatrix (h+k) := by
  unfold heightMatrix
  rw [← base_mul, ← Units.val_mul, ← map_mul, ← zpow_add]

private theorem heightMatrix_zero : heightMatrix 0 = 1 := by
  simp [heightMatrix, base_one]

private theorem heightMatrix_col (h : ℤ) (i : Fin 3) :
    heightMatrix h i 0 = (![1-h^2,2*h-h^2,h^2-h] : Fin 3 → ℤ) i := by
  have e := congrFun (NormalizedReflectionFrame.first_col_atMinus (b^h)) i
  have hh : (stableExponent (b^h)).toAdd = h := by
    simp [b, stableExponent]
  rw [hh] at e
  exact (base_jet_entry _ _ _).trans e

private theorem heightMatrix_col_one (h : ℤ) (i : Fin 3) :
    heightMatrix h i 1 = heightMatrix (h+1) i 0 := by
  rw [← heightMatrix_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_three, heightMatrix_col]

private theorem heightMatrix_col_two (h : ℤ) (i : Fin 3) :
    2 * heightMatrix h i 2 = heightMatrix (h+2) i 0 + 3 * heightMatrix h i 0 := by
  rw [← heightMatrix_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_three, heightMatrix_col]
  ring

private theorem heightMatrix_eq (h : ℤ) :
    heightMatrix h = !![1-h^2,-2*h-h^2,-2*h-2*h^2;
      2*h-h^2,1-h^2,2*h-2*h^2;h^2-h,h^2+h,1+2*h^2] := by
  apply Matrix.ext
  intro i j
  fin_cases j
  · fin_cases i <;> simp [heightMatrix_col]
  · fin_cases i <;> simp [heightMatrix_col_one, heightMatrix_col] <;> ring
  · have he := heightMatrix_col_two h i
    fin_cases i <;> simp [heightMatrix_col] at he ⊢ <;> nlinarith only [he]

private theorem normalized_row (w : F) (i : Fin 3) :
    (folded w).val 0 i =
      invert ((folded w⁻¹).val i 0) * (![1,1,LaurentNorm.s] : Fin 3 → R) i := by
  let X := folded w
  let form := NormalizedReflectionFrame.form
  let adj := MatrixAnisotropyBridge.adj (invert.toRingEquiv (R := ℤ))
  have h := NormalizedReflectionFrame.isometries.inv_mem (NormalizedReflectionFrame.folded_isometry w)
  change adj X⁻¹.val * form * X⁻¹.val = form at h
  have he : adj X⁻¹.val * form = form * X.val := by
    calc
      _ = (adj X⁻¹.val * form * X⁻¹.val) * X.val := by
        rw [Matrix.mul_assoc, Units.inv_mul, mul_one]
      _ = _ := by rw [h]
  have e := congrArg (fun m : M => m 0 i) he
  rw [show form = Matrix.diagonal ![1,1,LaurentNorm.s] from rfl,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.cons_val_zero, one_mul] at e
  rw [map_inv]
  exact e.symm

private theorem heightMatrix_row (h : ℤ) (i : Fin 3) :
    heightMatrix h 0 i = (![1-h^2,-2*h-h^2,-2*(h^2+h)] : Fin 3 → ℤ) i := by
  have he : heightMatrix h 0 i = atMinus ((folded (b^h)).val 0 i) := base_jet_entry _ _ _
  rw [he, normalized_row, map_mul, OrbitTurnHeight.atMinus_invert, ← zpow_neg, ← base_jet_entry]
  change heightMatrix (-h) i 0 * _ = _
  rw [heightMatrix_col]
  fin_cases i <;> simp [LaurentNorm.s, atMinus, eval₂_T]; ring

/-- A vertex pivot conjugated to its written-order stable height. -/
def pivot (h m : ℤ) : F := b^h * a^m * b^(-h)

/-- A product of height-labelled pivots with a final signed stable power. -/
def word (labels : List (ℤ × ℤ)) (exponent : ℤ) : F :=
  (labels.map fun p => pivot p.1 p.2).prod * b^exponent

private theorem base_jet_pivot (h m : ℤ) : base (jet (pivot h m)).val = 1 := by
  simp only [pivot, map_mul, Units.val_mul, base_mul, base_jet_a_power, mul_one]
  change heightMatrix h * heightMatrix (-h) = 1
  rw [heightMatrix_mul, add_neg_cancel, heightMatrix_zero]

private theorem tangent_jet_pivot (h m : ℤ) :
    tangent (jet (pivot h m)).val =
      heightMatrix h * (m • axisDerivative) * heightMatrix (-h) := by
  let X := (jet (b^h)).val
  let Y := (jet (a^m)).val
  let Z := (jet (b^(-h))).val
  have hxz : X*Z = 1 := by
    dsimp only [X,Z]
    rw [← Units.val_mul, ← map_mul, ← zpow_add, add_neg_cancel, zpow_zero, map_one, Units.val_one]
  have he : (jet (pivot h m)).val - 1 = X*(Y-1)*Z := by
    simp only [pivot, map_mul, Units.val_mul, X, Y, Z, mul_sub, sub_mul, mul_one]
    rw [hxz]
  have hY : base (Y-1) = 0 := by
    dsimp only [Y]
    rw [base_sub, base_jet_a_power, base_one, sub_self]
  have tY : tangent (Y-1) = m • axisDerivative := by
    dsimp only [Y]
    rw [tangent_sub, tangent_one, tangent_jet_a_power, sub_zero]
  have e := congrArg tangent he
  change tangent (jet (pivot h m)).val = base X * (m • axisDerivative) * base Z
  simpa only [tangent_sub, tangent_mul, tangent_one, sub_zero, hY, tY, base_mul,
    mul_zero, zero_add, zero_mul, add_zero] using e

private theorem jet_product (labels : List (ℤ × ℤ)) :
    let M := (labels.map fun p => (jet (pivot p.1 p.2))).prod
    base M.val = 1 ∧
      tangent M.val = (labels.map fun p => heightMatrix p.1 * (p.2 • axisDerivative) *
        heightMatrix (-p.1)).sum := by
  induction labels with
  | nil => simp [base_one, tangent_one]
  | cons p tail ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul, List.sum_cons]
    rw [base_mul, tangent_mul, base_jet_pivot, ih.1, ih.2, tangent_jet_pivot]
    simp [add_comm]

private theorem stable_pairing_zero (e : ℤ) (he : e = 1 ∨ e = -1) :
    (folded (b^e)).val 0 0 = 0 := by
  rcases he with rfl | rfl
  · rw [zpow_one]
    have h := congrFun NormalizedReflectionFrame.stable_col_zero (0 : Fin 3)
    simpa only [Matrix.col_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1)] using h
  · rw [zpow_neg_one, map_inv]
    exact NormalizedReflectionFrame.stable_inv_entry_zero

private theorem axisDerivative_smul (m : ℤ) :
    m • axisDerivative = Matrix.diagonal ![m,-m,0] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [axisDerivative, Matrix.smul_apply]

private theorem pivot_entry (h m e : ℤ) (he : e = 1 ∨ e = -1) :
    (heightMatrix h * (m • axisDerivative) * heightMatrix (e-h)) 0 0 =
      if e = 1 then 4*m*h*(1-h^2) else -4*m*h*(h+1)*(h+2) := by
  rw [axisDerivative_smul]
  rcases he with rfl | rfl <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three,
      heightMatrix_row, heightMatrix_col] <;> ring

private theorem sum_mul_entry (L : List Z) (Y : Z) (i j : Fin 3) :
    (L.sum * Y) i j = (L.map fun X => (X * Y) i j).sum := by
  induction L with
  | nil => simp
  | cons X L ih => simp [add_mul, ih]

/-- At the negative unit the first derivative of a normalized pairing with
signed exponent one is the cubic moment of its height-labelled pivots. -/
theorem first_pairing_jet (labels : List (ℤ × ℤ)) (e : ℤ) (he : e = 1 ∨ e = -1) :
    (ev ((folded (word labels e)).val 0 0)).snd =
      (labels.map fun p => if e = 1 then 4*p.2*p.1*(1-p.1^2)
        else -4*p.2*p.1*(p.1+1)*(p.1+2)).sum := by
  let M := (labels.map fun p => jet (pivot p.1 p.2)).prod
  have hm : jet (word labels e) = M * jet (b^e) := by
    simp [word, M, map_list_prod, List.map_map, Function.comp_def]
  change tangent (jet (word labels e)).val 0 0 = _
  rw [hm, Units.val_mul, tangent_mul, (jet_product labels).1, (jet_product labels).2,
    one_mul, Matrix.add_apply]
  have hs : tangent (jet (b^e)).val 0 0 = 0 := by
    change (ev ((folded (b^e)).val 0 0)).snd = 0
    rw [stable_pairing_zero e he, map_zero]
    rfl
  rw [hs, zero_add]
  change (_ * heightMatrix e) 0 0 = _
  simp only [sum_mul_entry, List.map_map, Function.comp_def, Matrix.mul_assoc]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [← Matrix.mul_assoc, heightMatrix_mul, show -p.1 + e = e-p.1 by omega,
    pivot_entry p.1 p.2 e he]

/-- The first-entry derivative on a word of signed stable exponent zero. -/
theorem first_pairing_jet_height_zero (labels : List (ℤ × ℤ)) :
    (ev ((folded (word labels 0)).val 0 0)).snd =
      (labels.map fun p => p.2 * (1 - 6*p.1^2 - 4*p.1^3)).sum := by
  have hw : jet (word labels 0) = (labels.map fun p => jet (pivot p.1 p.2)).prod := by
    simp [word, map_list_prod, List.map_map, Function.comp_def]
  change tangent (jet (word labels 0)).val 0 0 = _
  rw [hw, (jet_product labels).2]
  have h := sum_mul_entry (labels.map fun p =>
    heightMatrix p.1 * (p.2 • axisDerivative) * heightMatrix (-p.1)) (1 : Z) 0 0
  simp only [mul_one, List.map_map, Function.comp_def] at h
  rw [h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  rw [axisDerivative_smul]
  simp [Matrix.mul_apply, Fin.sum_univ_three, heightMatrix_row, heightMatrix_col]
  ring

/-- The third-entry derivative detects the raw cubic moment on a word of
signed stable exponent zero. -/
theorem third_axis_jet_height_zero (labels : List (ℤ × ℤ)) :
    (ev ((folded (word labels 0)).val 2 2)).snd =
      8 * (labels.map fun p => p.2 * p.1^3).sum := by
  have hw : jet (word labels 0) = (labels.map fun p => jet (pivot p.1 p.2)).prod := by
    simp [word, map_list_prod, List.map_map, Function.comp_def]
  change tangent (jet (word labels 0)).val 2 2 = _
  rw [hw, (jet_product labels).2]
  have h := sum_mul_entry (labels.map fun p =>
    heightMatrix p.1 * (p.2 • axisDerivative) * heightMatrix (-p.1)) (1 : Z) 2 2
  simp only [mul_one, List.map_map, Function.comp_def] at h
  rw [h]
  have hi (p : ℤ × ℤ) :
      (heightMatrix p.1 * (p.2 • axisDerivative) * heightMatrix (-p.1)) 2 2 =
        8 * (p.2 * p.1^3) := by
    rw [axisDerivative_smul, heightMatrix_eq, heightMatrix_eq]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    ring
  simp only [hi]
  clear hw h
  induction labels with
  | nil => simp
  | cons p tail ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private theorem sum_pos_of_mem {l : List ℤ} (hn : ∀ x ∈ l, 0 ≤ x)
    (hp : ∃ x ∈ l, 0 < x) : 0 < l.sum := by
  induction l with
  | nil => simp at hp
  | cons x l ih =>
    have hx := hn x (by simp)
    have hl : ∀ y ∈ l, 0 ≤ y := fun y hy => hn y (by simp [hy])
    by_cases hz : 0 < x
    · simp only [List.sum_cons]
      exact add_pos_of_pos_of_nonneg hz (List.sum_nonneg hl)
    · obtain ⟨y, hy, hy'⟩ := hp
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (hz hy').elim
      · simp only [List.sum_cons]
        exact add_pos_of_nonneg_of_pos hx (ih hl ⟨y, hy, hy'⟩)

/-- Pivots at nonpositive heights with nonnegative exponents give nonzero
first pairing at signed height one if a positive pivot is at height at most
minus two. The result allows arbitrarily many pivots. -/
theorem nonzero_of_nonnegative_pivots (labels : List (ℤ × ℤ))
    (hn : ∀ p ∈ labels, p.1 ≤ 0 ∧ 0 ≤ p.2)
    (hp : ∃ p ∈ labels, p.1 ≤ -2 ∧ 0 < p.2) :
    SingleEntry.outerPairing false (foldFree (word labels 1)) ≠ 0 := by
  intro hz
  rw [OrthogonalPath.first_pairing_eq] at hz
  have ht : 1 + t ≠ 0 := by
    intro h
    have hh := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
    norm_num [t, eval₂_T] at hh
  have he := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr ht)
  have h := first_pairing_jet labels 1 (Or.inl rfl)
  simp [he] at h
  have hs : 0 < (labels.map fun p => 4*p.2*p.1*(1-p.1^2)).sum := by
    apply sum_pos_of_mem
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨h₁,h₂⟩ := hn p hp
      rcases lt_or_eq_of_le h₁ with hlt|heq
      · have hs : 0 ≤ p.1*(1-p.1^2) := by
          apply mul_nonneg_of_nonpos_of_nonpos h₁
          have hn : p.1 ≤ -1 := by omega
          nlinarith [sq_nonneg (p.1 + 1)]
        rw [mul_assoc]
        exact mul_nonneg (by positivity) hs
      · simp [heq]
    · obtain ⟨p,hp,h₁,h₂⟩ := hp
      refine ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩, ?_⟩
      have h₃ : p.1*(1-p.1^2) > 0 := mul_pos_of_neg_of_neg (by omega) (by nlinarith [sq_nonneg (p.1 + 2)])
      rw [mul_assoc]
      exact mul_pos (by positivity) h₃
  omega

end

end Burau4.OuterPairingJet

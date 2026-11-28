import Proofs.CubicCollection
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace Burau4.SecondJet

open scoped commutatorElement
open FirstJet (F layer)
open Subgroup

private abbrev Mat := Matrix (Fin 6) (Fin 6) ℤ

private def upperBand (n : ℕ) (X : Mat) : Prop :=
  ∀ i j : Fin 6, j.val < i.val + n → X i j = 0

private theorem band_zero (n : ℕ) : upperBand n 0 := by
  intro i j hij
  rfl

private theorem band_weaken {n k : ℕ} {X : Mat} (hle : n ≤ k) (h : upperBand k X) :
    upperBand n X := by
  intro i j hij
  exact h i j (by omega)

private theorem band_add {n : ℕ} {X Y : Mat} (hx : upperBand n X) (hy : upperBand n Y) :
    upperBand n (X + Y) := by
  intro i j hij
  simp [Matrix.add_apply, hx i j hij, hy i j hij]

private theorem band_sub {n : ℕ} {X Y : Mat} (hx : upperBand n X) (hy : upperBand n Y) :
    upperBand n (X - Y) := by
  intro i j hij
  simp [Matrix.sub_apply, hx i j hij, hy i j hij]

private theorem band_mul {n k : ℕ} {X Y : Mat} (hx : upperBand n X) (hy : upperBand k Y) :
    upperBand (n+k) (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l hl
  by_cases h : l.val < i.val + n
  · rw [hx i l h, zero_mul]
  · rw [hy l j (by omega), mul_zero]

private theorem band_one : upperBand 0 (1 : Mat) := by
  intro i j hij
  have hne : i ≠ j := by
    intro eq
    subst j
    omega
  simp [hne]

private theorem band_product {n : ℕ} {X Y : Mat}
    (hx : upperBand n (X - 1)) (hy : upperBand n (Y - 1)) :
    upperBand n (X * Y - 1) := by
  have h : X * Y - 1 = (X - 1) + (Y - 1) + (X - 1) * (Y - 1) := by
      simp only [sub_mul, mul_sub, mul_one, one_mul]
      abel
  rw [h]
  exact band_add (band_add hx hy) (band_weaken (by omega) (band_mul hx hy))

-- The patterns pick a unimodular minor of the six homogeneous
-- degree-five bracket polynomials.
private def pattern : Fin 6 → (Fin 5 → Bool) := ![
  ![false, false, false, false, true],
  ![false, false, false, true, true],
  ![false, false, true, false, true],
  ![false, false, true, true, true],
  ![false, true, false, true, true],
  ![false, true, true, true, true]]

private def positionMatches (j : Fin 6) (g : Bool) (row : ℕ) : Bool :=
  pattern j ⟨row % 5, Nat.mod_lt _ (by decide)⟩ == g

private def forward (j : Fin 6) (g : Bool) : Mat :=
  fun i k => if i = k ∨ (k.val = i.val + 1 ∧ positionMatches j g i.val = true) then 1 else 0

private def backward (j : Fin 6) (g : Bool) : Mat :=
  fun i k => if i.val ≤ k.val ∧ ((List.range (k.val - i.val)).all
      (fun off => positionMatches j g (i.val + off))) = true then (-1) ^ (k.val - i.val) else 0

set_option maxRecDepth 5000 in
private def selectorUnit (j : Fin 6) (g : Bool) : Matˣ :=
  ⟨forward j g, backward j g,
    by fin_cases j <;> cases g <;> decide,
    by fin_cases j <;> cases g <;> decide⟩

private def detector (j : Fin 6) : F →* Matˣ := FreeGroup.lift (selectorUnit j)

private def wordMatrix (j : Fin 6) (w : F) : Mat := (detector j w).val

private theorem selector_upper (j : Fin 6) (g : Bool) :
    upperBand 1 (forward j g - 1) ∧ upperBand 1 (backward j g - 1) := by
  constructor <;> intro i k hik
  · have hn : k.val ≠ i.val + 1 := by omega
    by_cases he : i = k <;> simp [forward, he, hn]
  · by_cases he : i = k
    · subst k
      simp [backward]
    · have hv : i.val ≠ k.val := fun e => he (Fin.ext e)
      have hn : ¬ i.val ≤ k.val := by omega
      simp [backward, he, hn]

private theorem word_upper (j : Fin 6) (w : F) : upperBand 1 (wordMatrix j w - 1) := by
  induction w using FreeGroup.induction_on with
  | one => simpa [wordMatrix] using band_zero 1
  | of i =>
    simpa [wordMatrix, detector, selectorUnit] using (selector_upper j i).1
  | inv_of i ih =>
    simpa [wordMatrix, detector, selectorUnit] using (selector_upper j i).2
  | mul u v hu hv =>
    simpa [wordMatrix, map_mul, Units.val_mul] using band_product hu hv

private theorem word_band_zero (j : Fin 6) (w : F) : upperBand 0 (wordMatrix j w) := by
  have h := band_add (band_weaken (Nat.zero_le _) (word_upper j w)) band_one
  rwa [sub_add_cancel] at h

private theorem commutator_defect (j : Fin 6) (u v : F) :
    wordMatrix j ⁅u,v⁆ - 1 =
      ((wordMatrix j u - 1) * (wordMatrix j v - 1) -
        (wordMatrix j v - 1) * (wordMatrix j u - 1)) *
        (wordMatrix j u⁻¹ * wordMatrix j v⁻¹) := by
  let A := detector j u
  let B := detector j v
  have hy : (B.val * A.val) * (A⁻¹.val * B⁻¹.val) = 1 := by
    rw [← mul_assoc, mul_assoc B.val, Units.mul_inv, mul_one, Units.mul_inv]
  have hcancel : (A.val - 1) * (B.val - 1) - (B.val - 1) * (A.val - 1) =
      A.val * B.val - B.val * A.val := by
    simp only [sub_mul, mul_sub, mul_one, one_mul]
    abel
  simp only [wordMatrix, map_mul, commutatorElement_def, Units.val_mul, map_inv]
  change (A.val * B.val * A⁻¹.val * B⁻¹.val - 1) = _
  rw [hcancel, sub_mul, hy, ← mul_assoc]

private theorem band_commutator (j : Fin 6) {u v : F} {n k : ℕ}
    (hu : upperBand n (wordMatrix j u - 1)) (hv : upperBand k (wordMatrix j v - 1)) :
    upperBand (n+k) (wordMatrix j ⁅u,v⁆ - 1) := by
  rw [commutator_defect]
  have hleft := band_sub (band_mul hu hv) (by simpa only [Nat.add_comm] using band_mul hv hu)
  simpa only [Nat.add_zero] using
    band_mul hleft (band_mul (word_band_zero j u⁻¹) (word_band_zero j v⁻¹))

private def wordBand (j : Fin 6) (n : ℕ) : Subgroup F where
  carrier := {w | upperBand n (wordMatrix j w - 1) ∧ upperBand n (wordMatrix j w⁻¹ - 1)}
  one_mem' := by simpa [wordMatrix] using And.intro (band_zero n) (band_zero n)
  mul_mem' {u v} hu hv := by
    change upperBand n (wordMatrix j u - 1) ∧ upperBand n (wordMatrix j u⁻¹ - 1) at hu
    change upperBand n (wordMatrix j v - 1) ∧ upperBand n (wordMatrix j v⁻¹ - 1) at hv
    have hv₁ := band_product hu.1 hv.1
    have hv₂ := band_product hv.2 hu.2
    exact ⟨by simpa [wordMatrix, map_mul, Units.val_mul] using hv₁,
      by simpa [wordMatrix, mul_inv_rev, map_mul, Units.val_mul] using hv₂⟩
  inv_mem' {w} hw := by
    change upperBand n (wordMatrix j w - 1) ∧ upperBand n (wordMatrix j w⁻¹ - 1) at hw
    exact ⟨hw.2, by simpa using hw.1⟩

private theorem layer_band (j : Fin 6) (n : ℕ) : layer n ≤ wordBand j (n + 1) := by
  induction n with
  | zero =>
    intro w hw
    exact ⟨word_upper j w, word_upper j w⁻¹⟩
  | succ n ih =>
    change ⁅layer n, (⊤ : Subgroup F)⁆ ≤ _
    apply commutator_le.mpr
    intro u hu v hv
    have h : upperBand (n+1) (wordMatrix j u - 1) := (ih hu).1
    refine ⟨band_commutator j h (word_upper j v), ?_⟩
    simpa only [commutatorElement_inv, Nat.add_comm] using
      band_commutator j (word_upper j v) h

private def bracket (X Y : Mat) : Mat := X * Y - Y * X

private theorem band_bracket {m n : ℕ} {X Y : Mat}
    (hx : upperBand m X) (hy : upperBand n Y) :
    upperBand (m+n) (bracket X Y) :=
  band_sub (band_mul hx hy) (by simpa only [Nat.add_comm] using band_mul hy hx)

private def defect (j : Fin 6) (g : Bool) : Mat := forward j g - 1

private theorem word_defect (j : Fin 6) (g : Bool) :
    wordMatrix j (FreeGroup.of g) - 1 = defect j g := by
  simp [wordMatrix, detector, selectorUnit, defect]

private theorem lead_step (j : Fin 6) (u : F) (g : Bool) (n : ℕ) (Q : Mat)
    (hu : upperBand n (wordMatrix j u - 1))
    (hq : upperBand (n+1) (wordMatrix j u - 1 - Q)) :
    upperBand (n+2) (wordMatrix j ⁅u,FreeGroup.of g⁆ - 1 - bracket Q (defect j g)) := by
  let X := wordMatrix j u - 1
  let N := defect j g
  let V := wordMatrix j (u⁻¹ * (FreeGroup.of g)⁻¹)
  have hN : upperBand 1 N := (selector_upper j g).1
  have eqn : wordMatrix j ⁅u,FreeGroup.of g⁆ - 1 = bracket X N * V := by
    rw [commutator_defect, word_defect]
    simp [bracket, X, N, V, wordMatrix, map_mul, Units.val_mul]
  rw [eqn]
  change upperBand (n+2) (bracket X N * V - bracket Q N)
  have rearrange : bracket X N * V - bracket Q N =
      bracket X N * (V - 1) + bracket (X - Q) N := by
    simp only [bracket, sub_mul, mul_sub, mul_one]
    abel
  rw [rearrange]
  have hx : upperBand n X := hu
  have hXQ : upperBand (n+1) (X - Q) := hq
  have hp := band_mul (band_bracket hx hN) (word_upper j (u⁻¹ * (FreeGroup.of g)⁻¹))
  have hr := band_bracket hXQ hN
  exact band_add hp hr

private def wordTail (u : F) (gs : List Bool) : F :=
  gs.foldl (fun x g => ⁅x, FreeGroup.of g⁆) u

private def leadTail (j : Fin 6) (X : Mat) (gs : List Bool) : Mat :=
  gs.foldl (fun Y g => bracket Y (defect j g)) X

private theorem lead_tail (j : Fin 6) (u : F) (n : ℕ) (Q : Mat) (gs : List Bool)
    (hu : upperBand n (wordMatrix j u - 1))
    (hq : upperBand (n+1) (wordMatrix j u - 1 - Q)) :
    upperBand (n+gs.length+1) (wordMatrix j (wordTail u gs) - 1 - leadTail j Q gs) := by
  induction gs generalizing u n Q with
  | nil => simpa [wordTail, leadTail] using hq
  | cons g gs ih =>
    change upperBand (n + (gs.length+1)+1)
      (wordMatrix j (wordTail ⁅u,FreeGroup.of g⁆ gs) - 1 - leadTail j (bracket Q (defect j g)) gs)
    have hc := band_commutator j hu (word_upper j (FreeGroup.of g))
    have hh := ih ⁅u,FreeGroup.of g⁆ (n+1) (bracket Q (defect j g)) hc (lead_step j u g n Q hu hq)
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

private def basisTail : Fin 6 → List Bool := ![
  [false, false, false], [false, false, true], [false, true, false],
  [false, true, true], [true, true, false], [true, true, true]]

private theorem basis_tail (i : Fin 6) :
    basisFive i = wordTail FirstJet.c (basisTail i) := by
  fin_cases i <;> rfl

private def leadFive (j i : Fin 6) : Mat :=
  leadTail j (bracket (defect j false) (defect j true)) (basisTail i)

private theorem basis_lead (j i : Fin 6) :
    wordMatrix j (basisFive i) 0 5 = leadFive j i 0 5 := by
  have hlen : (basisTail i).length = 3 := by fin_cases i <;> rfl
  have hbase : upperBand 2 (wordMatrix j FirstJet.c - 1) :=
    band_commutator j (word_upper j FirstJet.a) (word_upper j FirstJet.b)
  have he : upperBand 2 (wordMatrix j FirstJet.a - 1 - defect j false) := by
    rw [word_defect, sub_self]
    exact band_zero 2
  have hq : upperBand 3 (wordMatrix j FirstJet.c - 1 - bracket (defect j false) (defect j true)) :=
    lead_step j FirstJet.a true 1 (defect j false) (word_upper j FirstJet.a) he
  have h := lead_tail j FirstJet.c 2 _ (basisTail i) hbase hq
  rw [hlen, ← basis_tail] at h
  have hx := h 0 5 (by decide)
  have hz : (1 : Mat) 0 5 = 0 := by decide
  simpa [Matrix.sub_apply, hz, leadFive, sub_eq_zero] using hx

private def coefficientTable : Mat := !![
  -1, 0, 0, 0, 0, 0;
  0, 1, 1, 0, 0, 0;
  0, -3, -2, 0, 0, 0;
  0, 0, 0, -1, -1, 0;
  0, 0, 0, 2, 3, 0;
  0, 0, 0, 0, 0, 1]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem table_correct (j i : Fin 6) :
    leadFive j i 0 5 = coefficientTable j i := by
  fin_cases j <;> fin_cases i <;> decide

private def fifthCoord (j : Fin 6) : (layer 4) →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd ((wordMatrix j w.val - 1) 0 5)
  map_one' := by simp [wordMatrix]
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change (wordMatrix j (u.val*v.val) - 1) 0 5 =
      (wordMatrix j u.val - 1) 0 5 + (wordMatrix j v.val - 1) 0 5
    let X := wordMatrix j u.val
    let Y := wordMatrix j v.val
    have h := band_mul (layer_band j 4 u.property).1 (layer_band j 4 v.property).1
    have he : ((X-1)*(Y-1)) 0 5 = 0 := h 0 5 (by decide)
    have exp : X*Y-1 = (X-1)+(Y-1)+(X-1)*(Y-1) := by
      simp only [sub_mul, mul_sub, mul_one, one_mul]
      abel
    rw [show wordMatrix j (u.val*v.val) = X*Y by simp [X, Y, wordMatrix, Units.val_mul], exp]
    simp [Matrix.add_apply, he, X, Y] at ⊢

private def basisElt (i : Fin 6) : layer 4 := ⟨basisFive i, basisFive_mem i⟩

private theorem coord_basis (j i : Fin 6) :
    (fifthCoord j (basisElt i)).toAdd = coefficientTable j i := by
  change (wordMatrix j (basisFive i) - 1) 0 5 = _
  have h : (1 : Mat) 0 5 = 0 := by decide
  simp only [Matrix.sub_apply, h, sub_zero, basis_lead, table_correct]

private def collectedElt (k : Fin 6 → ℤ) : layer 4 :=
  (List.ofFn (fun i => basisElt i ^ k i)).prod

private theorem collected_val (k : Fin 6 → ℤ) : (collectedElt k).val = wordFiveProduct k := by
  change (layer 4).subtype (collectedElt k) = _
  simp [collectedElt, wordFiveProduct, basisElt]

private theorem coord_collected (j : Fin 6) (k : Fin 6 → ℤ) :
    (fifthCoord j (collectedElt k)).toAdd = ∑ i, k i * coefficientTable j i := by
  simp [collectedElt, List.ofFn_succ, Fin.sum_univ_succ, toAdd_mul, coord_basis]

/-- The selected six commutator classes are independent modulo the sixth
lower central subgroup. -/
theorem wordFiveProduct_mem_sixth_iff (k : Fin 6 → ℤ) :
    wordFiveProduct k ∈ layer 5 ↔ k = 0 := by
  constructor
  · intro h
    have hco (j : Fin 6) : (fifthCoord j (collectedElt k)).toAdd = 0 := by
      change (wordMatrix j (collectedElt k).val - 1) 0 5 = 0
      rw [collected_val]
      exact ((layer_band j 5 h).1) 0 5 (by decide)
    have hz (j : Fin 6) : (∑ i, k i * coefficientTable j i) = 0 :=
      (coord_collected j k).symm.trans (hco j)
    have h₀ := hz 0
    have h₁ := hz 1
    have h₂ := hz 2
    have h₃ := hz 3
    have h₄ := hz 4
    have h₅ := hz 5
    norm_num [coefficientTable, Fin.sum_univ_succ] at h₀ h₁ h₂ h₃ h₄ h₅
    have e₀ : k 0 = 0 := by omega
    have e₁ : k 1 = 0 := by omega
    have e₂ : k 2 = 0 := by omega
    have e₃ : k 3 = 0 := by omega
    have e₄ : k 4 = 0 := by omega
    have e₅ : k 5 = 0 := by omega
    funext i
    fin_cases i <;> first | exact e₀ | exact e₁ | exact e₂ | exact e₃ | exact e₄ | exact e₅
  · rintro rfl
    simp [wordFiveProduct, List.ofFn_succ]

end Burau4.SecondJet

import Proofs.OuterPairingJet
import Proofs.HalfTurnTrace
import Mathlib.LinearAlgebra.Vandermonde

/-! Two centered signed-height moments of a half-turn square. -/

namespace Burau4.HalfTurnMoments

open OuterPairingJet NormalizedReflectionFrame

noncomputable section

private abbrev F := FreeGroup Bool
private abbrev a : F := FreeGroup.of false
private abbrev b : F := FreeGroup.of true

private def pivots (labels : List (ℤ × ℤ)) : F :=
  (labels.map fun p => pivot p.1 p.2).prod

private def reflected (labels : List (ℤ × ℤ)) (e : ℤ) : List (ℤ × ℤ) :=
  labels.map fun p => (e - p.1, -p.2)

private theorem invert_power (i : Bool) (m : ℤ) :
    invertGenerators ((FreeGroup.of i)^m) = (FreeGroup.of i)^(-m) := by
  rw [map_zpow, invertGenerators, FreeGroup.lift_apply_of, inv_zpow, zpow_neg]

private theorem reflect_pivot (h m e : ℤ) :
    b^e * invertGenerators (pivot h m) * b^(-e) = pivot (e-h) (-m) := by
  simp only [pivot, map_mul, invert_power, neg_neg]
  calc
    b^e * (b^(-h) * a^(-m) * b^h) * b^(-e) =
        (b^e * b^(-h)) * a^(-m) * (b^h * b^(-e)) := by group
    _ = b^(e-h) * a^(-m) * b^(-(e-h)) := by
      rw [← zpow_add, ← zpow_add, show e + -h = e-h by omega,
        show h + -e = -(e-h) by omega]

private theorem reflect_pivots (labels : List (ℤ × ℤ)) (e : ℤ) :
    b^e * invertGenerators (pivots labels) * b^(-e) = pivots (reflected labels e) := by
  induction labels with
  | nil =>
    simp [pivots, reflected]
  | cons p tail ih =>
    change b^e * invertGenerators (pivot p.1 p.2 * pivots tail) * b^(-e) =
      pivot (e-p.1) (-p.2) * pivots (reflected tail e)
    rw [map_mul]
    calc
      b^e * (invertGenerators (pivot p.1 p.2) *
          invertGenerators (pivots tail)) * b^(-e) =
        (b^e * invertGenerators (pivot p.1 p.2) * b^(-e)) *
          (b^e * invertGenerators (pivots tail) * b^(-e)) := by
        simp only [zpow_neg]
        group
      _ = pivot (e-p.1) (-p.2) * pivots (reflected tail e) := by
        rw [reflect_pivot, ih]

private theorem half_turn_word (labels : List (ℤ × ℤ)) (e : ℤ) :
    word labels e * invertGenerators (word labels e) =
      word (labels ++ reflected labels e) 0 := by
  change (pivots labels * b^e) * invertGenerators (pivots labels * b^e) =
    pivots (labels ++ reflected labels e) * b^0
  rw [map_mul, invert_power true e, zpow_zero, mul_one]
  have hp : pivots (labels ++ reflected labels e) =
      pivots labels * pivots (reflected labels e) := by simp [pivots]
  rw [hp, ← reflect_pivots]
  group

private def axis (i : Bool) : Multiplicative ℤ →* Heisenberg where
  toFun z := if i then ⟨0,z.toAdd,0⟩ else ⟨z.toAdd,0,0⟩
  map_one' := by cases i <;> rfl
  map_mul' x y := by cases i <;> ext <;> simp

private theorem heis_power (i : Bool) (m : ℤ) :
    heisenbergQuotient ((FreeGroup.of i)^m) = axis i (Multiplicative.ofAdd m) := by
  have h : heisenbergQuotient (FreeGroup.of i) = axis i (Multiplicative.ofAdd 1) := by
    cases i <;> simp [heisenbergQuotient, Heisenberg.step, axis]
  rw [map_zpow, h, ← (axis i).map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

private theorem heis_pivot (h m : ℤ) :
    heisenbergQuotient (pivot h m) = ⟨m,0,-(h*m)⟩ := by
  simp only [pivot, map_mul, heis_power]
  ext <;> simp [axis, mul_comm]

private theorem heis_pivots (labels : List (ℤ × ℤ)) :
    heisenbergQuotient (pivots labels) =
      ⟨(labels.map Prod.snd).sum, 0, -(labels.map fun p => p.1*p.2).sum⟩ := by
  induction labels with
  | nil => rfl
  | cons p tail ih =>
    simp only [pivots, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    rw [heis_pivot, ih]
    ext <;> simp [add_comm]

private theorem heis_height_zero (labels : List (ℤ × ℤ)) :
    (heisenbergQuotient (word labels 0)).area = -(labels.map fun p => p.1*p.2).sum := by
  change (heisenbergQuotient (pivots labels * b^0)).area = _
  rw [zpow_zero, mul_one, heis_pivots]

private theorem sum_reflected (labels : List (ℤ × ℤ)) (e : ℤ) (f : ℤ × ℤ → ℤ) :
    ((labels ++ reflected labels e).map f).sum =
      (labels.map fun p => f p + f (e-p.1,-p.2)).sum := by
  simp only [reflected, List.map_append, List.map_map, List.sum_append, Function.comp_def]
  induction labels with
  | nil => simp
  | cons p tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    ring

/-- The signed power of each pivot, weighted by its centered height. -/
def moment (labels : List (ℤ × ℤ)) (e : ℤ) (k : ℕ) : ℤ :=
  (labels.map fun p => p.2 * (2*p.1-e)^k).sum

private theorem first_moment_sum (labels : List (ℤ × ℤ)) (e : ℤ) :
    ((labels ++ reflected labels e).map fun p => p.1*p.2).sum = moment labels e 1 := by
  rw [sum_reflected]
  unfold moment
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp
  ring

private theorem cubic_moment_sum (labels : List (ℤ × ℤ)) (e : ℤ) :
    ((labels ++ reflected labels e).map
      fun p => p.2*(1-6*p.1^2-4*p.1^3)).sum =
        -(moment labels e 3 + 3*e*(e+2)*moment labels e 1) := by
  rw [sum_reflected]
  induction labels with
  | nil => simp [moment]
  | cons p tail ih =>
    simp only [moment, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

/-- An integral Burau kernel half-turn square forces the first and third
centered signed-height moments of its half-word to vanish. -/
theorem of_square_kernel (labels : List (ℤ × ℤ)) (e : ℤ)
    (h : rho (foldFree (word labels e * invertGenerators (word labels e))) = 1) :
    moment labels e 1 = 0 ∧ moment labels e 3 = 0 := by
  rw [half_turn_word] at h
  have ha := congrArg Heisenberg.area (heisenberg_eq_one_of_rho_eq_one h)
  rw [heis_height_zero, first_moment_sum, Heisenberg.one_area] at ha
  have h₁ : moment labels e 1 = 0 := by omega
  have hf := (rho_eq_one_iff _).mp h
  have hd := first_pairing_jet_height_zero (labels ++ reflected labels e)
  rw [hf, Units.val_one, Matrix.one_apply_eq, map_one, cubic_moment_sum, h₁] at hd
  refine ⟨h₁, ?_⟩
  change 0 = _ at hd
  omega

/-- The centered moment screen applies directly to an odd trace-one matrix. -/
theorem of_trace_one (labels : List (ℤ × ℤ)) (e : ℤ)
    (h : (odd (word labels e)).val.trace = 1) :
    moment labels e 1 = 0 ∧ moment labels e 3 = 0 :=
  of_square_kernel labels e ((HalfTurnTrace.trace_iff_kernel _).mp h)

/-- The signed total of pivot exponents weighted by a power of their height. -/
def rawMoment (labels : List (ℤ × ℤ)) (k : ℕ) : ℤ :=
  (labels.map fun p => p.2 * p.1^k).sum

private theorem raw_first_entry_sum (labels : List (ℤ × ℤ)) :
    (labels.map fun p => p.2*(1-6*p.1^2-4*p.1^3)).sum =
      rawMoment labels 0 - 6*rawMoment labels 2 - 4*rawMoment labels 3 := by
  induction labels with
  | nil => simp [rawMoment]
  | cons p tail ih =>
    simp only [rawMoment, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

/-- A folding kernel word with zero stable exponent has zero signed raw
height moments in every degree from zero through three. -/
theorem raw_moments_of_kernel (labels : List (ℤ × ℤ))
    (h : rho (foldFree (word labels 0)) = 1) :
    rawMoment labels 0 = 0 ∧ rawMoment labels 1 = 0 ∧
      rawMoment labels 2 = 0 ∧ rawMoment labels 3 = 0 := by
  have heis := heisenberg_eq_one_of_rho_eq_one h
  have h₀ : rawMoment labels 0 = 0 := by
    have hx := congrArg Heisenberg.x heis
    change (heisenbergQuotient (pivots labels * b^0)).x = 0 at hx
    rw [zpow_zero, mul_one, heis_pivots] at hx
    simpa [rawMoment] using hx
  have h₁ : rawMoment labels 1 = 0 := by
    have ha := congrArg Heisenberg.area heis
    rw [heis_height_zero, Heisenberg.one_area] at ha
    have hh : -(rawMoment labels 1) = 0 := by
      simpa [rawMoment, mul_comm] using ha
    omega
  have hf := (rho_eq_one_iff _).mp h
  have h₃ : rawMoment labels 3 = 0 := by
    have hd := third_axis_jet_height_zero labels
    rw [hf, Units.val_one, Matrix.one_apply_eq, map_one] at hd
    change 0 = 8 * rawMoment labels 3 at hd
    omega
  have h₂ : rawMoment labels 2 = 0 := by
    have hd := first_pairing_jet_height_zero labels
    rw [hf, Units.val_one, Matrix.one_apply_eq, map_one, raw_first_entry_sum, h₀, h₃] at hd
    change 0 = _ at hd
    omega
  exact ⟨h₀, h₁, h₂, h₃⟩

/-- The signed sum of exponents of the pivots at the specified height. -/
def heightWeight (labels : List (ℤ × ℤ)) (h : ℤ) : ℤ :=
  (labels.map fun p => if p.1 = h then p.2 else 0).sum

private theorem grouped_moment {n : ℕ} (heights : Fin n → ℤ)
    (hinj : Function.Injective heights) (labels : List (ℤ × ℤ))
    (hcover : ∀ p ∈ labels, ∃ i, heights i = p.1) (k : ℕ) :
    (∑ i, heightWeight labels (heights i) * (heights i)^k) = rawMoment labels k := by
  classical
  induction labels with
  | nil => simp [heightWeight, rawMoment]
  | cons p tail ih =>
    have ht := ih (fun q hq => hcover q (by simp [hq]))
    obtain ⟨i, hi⟩ := hcover p (by simp)
    have hp : (∑ j : Fin n, (if p.1 = heights j then p.2 else 0) * (heights j)^k) =
        p.2 * p.1^k := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hj
        have hne : p.1 ≠ heights j := fun hj' => hj (hinj (hj'.symm.trans hi.symm))
        simp [hne]
      · simp
    simp only [heightWeight, rawMoment, List.map_cons, List.sum_cons,
      add_mul, Finset.sum_add_distrib]
    rw [hp, show (∑ i, ((tail.map fun q => if q.1 = heights i then q.2 else 0).sum) *
        (heights i)^k) = (tail.map fun q => q.2 * q.1^k).sum from ht]

/-- If four heights cover a kernel word's pivots, the total exponent vanishes
at every covered height. The heights and pivot exponents may be unbounded. -/
theorem height_weights_eq_zero {n : ℕ} (heights : Fin n → ℤ)
    (hinj : Function.Injective heights) (hn : n ≤ 4) (labels : List (ℤ × ℤ))
    (hcover : ∀ p ∈ labels, ∃ i, heights i = p.1)
    (h : rho (foldFree (word labels 0)) = 1) :
    (fun i => heightWeight labels (heights i)) = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := raw_moments_of_kernel labels h
  apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj
  intro j
  rw [grouped_moment heights hinj labels hcover]
  have hj : (j : ℕ) < 4 := j.isLt.trans_le hn
  rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ (j : ℕ) = 3 by omega) with
    h' | h' | h' | h'
  · simpa [h'] using h₀
  · simpa [h'] using h₁
  · simpa [h'] using h₂
  · simpa [h'] using h₃

end

end Burau4.HalfTurnMoments

import Proofs.LowSpanCycles
import Proofs.SingleEntry

/-! Pairings with the starting line of an arbitrary Laurent edge path. -/

namespace Burau4.OrthogonalPath

open Matrix LaurentPolynomial

noncomputable section

local notation "s" => LaurentNorm.s

/-- The last coordinate stores the pairing with the transverse vector
divided by the fixed weight `s`. -/
def advance (v : Fin 3 → R) (turn : R × R) : Fin 3 → R :=
  ![v 1, v 0 * turn.1 + s * v 2 * turn.2,
    -(v 0 * invert turn.2) + v 2 * invert turn.1]

/-- The two axial pairings and the scaled transverse pairing after a
sequence of turns starting with pairings `(1, 0, 0)`. -/
def pairings (turns : List (R × R)) : Fin 3 → R :=
  turns.foldl advance ![1, 0, 0]

private def actualRow (v : Fin 3 → R) : Fin 3 → R := ![v 0, v 1, s * v 2]

private def matrix (turn : R × R) : M := LowSpanCycles.turn turn.1 turn.2

private theorem actualRow_advance (v : Fin 3 → R) (p : R × R) :
    actualRow (advance v p) = actualRow v ᵥ* matrix p := by
  funext i
  fin_cases i <;>
    simp [advance, actualRow, matrix, LowSpanCycles.turn, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three]
  ring

private theorem actualRow_fold (turns : List (R × R)) (v : Fin 3 → R) :
    actualRow (turns.foldl advance v) =
      actualRow v ᵥ* (turns.map matrix).prod := by
  induction turns generalizing v with
  | nil => simp
  | cons p turns ih =>
    rw [List.foldl_cons, ih, actualRow_advance, vecMul_vecMul]
    rfl

/-- The recurrence gives the first row of the transported matrix, with
the transverse pairing recovered by multiplying by `s`. -/
theorem pairings_eq_row (turns : List (R × R)) :
    ![pairings turns 0, pairings turns 1, s * pairings turns 2] =
      (turns.map matrix).prod 0 := by
  change actualRow (turns.foldl advance ![1, 0, 0]) = _
  rw [actualRow_fold]
  have h : actualRow (![1, 0, 0] : Fin 3 → R) = Pi.single 0 1 := by
    funext i
    fin_cases i <;> simp [actualRow]
  rw [h, Matrix.single_one_vecMul]
  rfl

/-- Appending a turn updates the three pairings by the fixed Laurent
recurrence, at any path length. -/
theorem pairings_append (turns : List (R × R)) (p : R × R) :
    pairings (turns ++ [p]) = advance (pairings turns) p := by
  simp [pairings, List.foldl_append]

/-- In a closing turn, the old axial and transverse coordinates have
the same Laurent quotient against the two prescribed turn coordinates. -/
theorem closing_turn_coordinates (v : Fin 3 → R) (p : R × R)
    (hn : LaurentNorm.scalar p.1 + s * LaurentNorm.scalar p.2 = 1)
    (hz : advance v p 1 = 0) :
    v 0 = -(s * p.2) * advance v p 2 ∧ v 2 = p.1 * advance v p 2 := by
  simp [advance, LaurentNorm.scalar] at hn hz ⊢
  constructor
  · linear_combination -(v 0) * hn + invert p.1 * hz
  · linear_combination -(v 2) * hn + invert p.2 * hz

/-- Under a specialization killing the transverse weight, exactly one of
the two axial pairings is a unit and its position alternates. -/
theorem axial_pairings_at_weight_zero {K : Type*} [CommRing K]
    (eval : R →+* K) (hs : eval s = 0) (turns : List (R × R))
    (hn : ∀ p ∈ turns, LaurentNorm.scalar p.1 + s * LaurentNorm.scalar p.2 = 1) :
    if Even turns.length then
      IsUnit (eval (pairings turns 0)) ∧ eval (pairings turns 1) = 0
    else eval (pairings turns 0) = 0 ∧ IsUnit (eval (pairings turns 1)) := by
  induction turns using List.reverseRecOn with
  | nil => simp [pairings]
  | append_singleton turns p ih =>
    have ht := ih (fun q hq => hn q (List.mem_append_left _ hq))
    have hd := congrArg eval (hn p (by simp))
    simp [LaurentNorm.scalar, hs] at hd
    have hunit := IsUnit.of_mul_eq_one _ hd
    simp only [pairings_append, List.length_append, List.length_singleton, Nat.even_add_one]
    by_cases he : Even turns.length
    · simp [he] at ht ⊢
      exact ⟨by simpa [advance] using ht.2, by
        simpa [advance, hs] using ht.1.mul hunit⟩
    · simp [he] at ht ⊢
      exact ⟨by simpa [advance] using ht.2, by simp [advance, hs, ht.1]⟩

private def atOneModTwo : R →+* ZMod 2 :=
  eval₂ (Int.castRingHom (ZMod 2)) (1 : (ZMod 2)ˣ)

/-- An even-edge path with norm-one turns has nonzero pairing between
its endpoints. The initial edge accounts for one edge beyond the turns. -/
theorem endpoint_ne_zero_of_even_edges (turns : List (R × R))
    (he : Even (turns.length + 1))
    (hn : ∀ p ∈ turns, LaurentNorm.scalar p.1 + s * LaurentNorm.scalar p.2 = 1) :
    pairings turns 1 ≠ 0 := by
  have hs : atOneModTwo s = 0 := by
    norm_num [atOneModTwo, LaurentNorm.s, eval₂_T]
    exact ZMod.natCast_self 2
  have hb := axial_pairings_at_weight_zero atOneModTwo hs turns hn
  rw [Nat.even_add_one] at he
  rw [ite_eq_right he] at hb
  intro h
  exact hb.2.ne_zero (by rw [h, map_zero])

/-- The pairing for two first axes in the original Artin frame is the
first diagonal entry in the normalized frame, up to the fixed scalar. -/
theorem first_pairing_eq (w : FreeGroup Bool) :
    SingleEntry.outerPairing false (foldFree w) =
      -(1 + t) * (NormalizedReflectionFrame.folded w).val 0 0 := by
  let D : M := !![1, 0, 1; 0, 0, 1+t; 0, t, t]
  let v : Fin 3 → R := ![-(1+t), 1, 0]
  let W := (rho (foldFree w)).val
  let N := (NormalizedReflectionFrame.folded w).val
  have intertwines : W * D = D * N := NormalizedReflectionFrame.intertwines w
  have hscaled : v ᵥ* D = fun i => -(1+t) * (Pi.single 0 1 : Fin 3 → R) i := by
    funext i
    fin_cases i <;> simp [v, D, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h := congrArg (fun X : M => (v ᵥ* X) 0) intertwines
  simp only [← vecMul_vecMul] at h
  have lhs : ((v ᵥ* W) ᵥ* D) 0 = (v ᵥ* W) 0 := by
    simp [D, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have rhs : ((v ᵥ* D) ᵥ* N) 0 = -(1+t) * N 0 0 := by
    rw [hscaled]
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  rw [lhs, rhs] at h
  simpa [SingleEntry.outerPairing_eq_vecMul, v, N, W] using h

private abbrev V := Fin 3 → R
private abbrev J := NormalizedReflectionFrame.form
private abbrev U := NormalizedReflectionFrame.isometries
private abbrev adj := MatrixAnisotropyBridge.adj (invert.toRingEquiv (R := ℤ))

/-- The Hermitian pairing in the normalized Laurent lattice. -/
def pairing (x y : V) : R := (fun i => invert (x i)) ⬝ᵥ (J *ᵥ y)

/-- The reference axis with coordinate one in position `i`. -/
def axis (i : Fin 3) : V := Pi.single i 1

theorem pairing_axis_zero (v : V) : pairing (axis 0) v = v 0 := by
  simp [pairing, axis, J, NormalizedReflectionFrame.form, dotProduct, mulVec_diagonal, Pi.single_apply]

theorem pairing_axis_one (v : V) : pairing (axis 1) v = v 1 := by
  simp [pairing, axis, J, NormalizedReflectionFrame.form, dotProduct, mulVec_diagonal, Pi.single_apply]

theorem pairing_preserved {F : Mˣ} (hf : F ∈ U) (x y : V) :
    pairing (F.val *ᵥ x) (F.val *ᵥ y) = pairing x y := by
  change adj F.val * J * F.val = J at hf
  have bar : (fun i => invert ((F.val *ᵥ x) i)) = (fun i => invert (x i)) ᵥ* adj F.val := by
    funext i
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, MatrixAnisotropyBridge.adj, mul_comm]
  unfold pairing
  rw [bar, Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.mul_assoc, hf, ← dotProduct_mulVec]

private theorem pairing_mem_frame (F : Mˣ) (hf : F ∈ U) (i : Fin 3) (v : V) :
    pairing (F.val.col i) v = pairing (axis i) (F⁻¹.val *ᵥ v) := by
  calc
    _ = pairing (F.val *ᵥ axis i) (F.val *ᵥ (F⁻¹.val *ᵥ v)) := by
      rw [axis, Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Units.mul_inv, one_mulVec]
    _ = _ := pairing_preserved hf _ _

private theorem norm_of_middle_zero (v : V) (h : v 1 = 0) :
    pairing v v = LaurentNorm.scalar (v 0) + s * LaurentNorm.scalar (v 2) := by
  simp [pairing, J, NormalizedReflectionFrame.form, dotProduct, mulVec_diagonal,
    Fin.sum_univ_three, LaurentNorm.scalar, h]
  ring

private def turnUnit (p : R × R) (h : LaurentNorm.scalar p.1 + s * LaurentNorm.scalar p.2 = 1) :
    Mˣ :=
  ((Matrix.isUnit_iff_isUnit_det (matrix p)).mpr (by
    rw [matrix, LowSpanCycles.turn_det _ _ h]
    exact isUnit_one.neg)).unit

private theorem turnUnit_val (p : R × R) (h : LaurentNorm.scalar p.1 + s * LaurentNorm.scalar p.2 = 1) :
    (turnUnit p h).val = matrix p := by
  unfold turnUnit
  exact IsUnit.unit_spec _

private theorem realize_turn (F : Mˣ) (hf : F ∈ U) (v : V) (hv : pairing v v = 1)
    (ho : pairing (F.val.col 1) v = 0) :
    ∃ p : R × R, ∃ hp : LaurentNorm.scalar p.1 + s * LaurentNorm.scalar p.2 = 1,
      turnUnit p hp ∈ U ∧ (F * turnUnit p hp).val.col 1 = v := by
  let w := F⁻¹.val *ᵥ v
  have hz : w 1 = 0 := by simpa only [pairing_mem_frame F hf, w, pairing_axis_one] using ho
  have hww : F.val *ᵥ w = v := by simp [w, Matrix.mulVec_mulVec]
  have hn : LaurentNorm.scalar (w 0) + s * LaurentNorm.scalar (w 2) = 1 := by
    rw [← norm_of_middle_zero w hz, ← pairing_preserved hf, hww, hv]
  refine ⟨(w 0, w 2), hn, ?_, ?_⟩
  · change adj (turnUnit _ _).val * J * (turnUnit _ _).val = J
    rw [turnUnit_val]
    exact LowSpanCycles.turn_isometry _ _ hn
  · rw [Units.val_mul, turnUnit_val, Matrix.col_mul_eq_mulVec_col, ← hww]
    congr 1
    funext i
    fin_cases i <;> simp [matrix, LowSpanCycles.turn, Matrix.col, hz]

private theorem first_col_after_turn (F : Mˣ) (p : R × R)
    (hp : LaurentNorm.scalar p.1 + s * LaurentNorm.scalar p.2 = 1) :
    (F * turnUnit p hp).val.col 0 = F.val.col 1 := by
  have h₀ : (matrix p).col 0 = axis 1 := by
    funext i
    fin_cases i <;> simp [matrix, LowSpanCycles.turn, Matrix.col, axis]
  rw [Units.val_mul, turnUnit_val, Matrix.col_mul_eq_mulVec_col, h₀,
    axis, Matrix.mulVec_single_one]

/-- An integral norm-one column orthogonal to the first axis completes
that axis to an integral isometric edge frame. -/
theorem initial_edge (v : V) (hn : pairing v v = 1) (ho : pairing (axis 0) v = 0) :
    ∃ F : Mˣ, F ∈ U ∧ F.val.col 0 = axis 0 ∧ F.val.col 1 = v := by
  open NormalizedReflectionFrame in
  obtain ⟨p, hp, hu, hcol⟩ := realize_turn swap swap_mem_isometries v hn
    (by simpa only [swap_col_one, axis] using ho)
  refine ⟨swap * turnUnit p hp, U.mul_mem NormalizedReflectionFrame.swap_mem_isometries hu,
    ?_, hcol⟩
  rw [first_col_after_turn, NormalizedReflectionFrame.swap_col_one, axis]

private theorem turn_product_realizes (F : Mˣ) (hf : F ∈ U) (rest : List V)
    (hn : ∀ v ∈ rest, pairing v v = 1)
    (ho : (F.val.col 1 :: rest).IsChain (fun v w => pairing v w = 0)) :
    ∃ turns : List (R × R), turns.length = rest.length ∧
      (∀ p ∈ turns, LaurentNorm.scalar p.1 + s * LaurentNorm.scalar p.2 = 1) ∧
      (F.val * (turns.map matrix).prod).col 1 = rest.getLastD (F.val.col 1) := by
  induction rest generalizing F with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons v rest ih =>
    obtain ⟨hadj, hchain⟩ := List.isChain_cons_cons.mp ho
    obtain ⟨p, hp, hturn, hcol⟩ := realize_turn F hf v (hn v (by simp)) hadj
    obtain ⟨turns, hlen, hall, hend⟩ :=
      ih (F * turnUnit p hp) (U.mul_mem hf hturn) (fun u hu => hn u (by simp [hu]))
        (by simpa only [hcol] using hchain)
    refine ⟨p :: turns, by simp [hlen], ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp
      · exact hall q hq
    · simp only [Units.val_mul, turnUnit_val, List.map_cons, List.prod_cons] at hcol hend ⊢
      rw [← Matrix.mul_assoc, hend, hcol]
      cases rest <;> rfl

/-- Every Laurent path of unit axes starting with the columns of an
isometric edge frame is represented by norm-one turns. The scalar
recurrence gives the pairing between the initial and final axes. -/
theorem realize_pairing (F : Mˣ) (hf : F ∈ U) (rest : List V)
    (hn : ∀ v ∈ rest, pairing v v = 1)
    (ho : (F.val.col 1 :: rest).IsChain (fun v w => pairing v w = 0)) :
    ∃ turns : List (R × R), turns.length = rest.length ∧
      (∀ p ∈ turns, LaurentNorm.scalar p.1 + s * LaurentNorm.scalar p.2 = 1) ∧
      pairing (F.val.col 0) (rest.getLastD (F.val.col 1)) = pairings turns 1 := by
  obtain ⟨turns, hlen, hturns, hend⟩ := turn_product_realizes F hf rest hn ho
  refine ⟨turns, hlen, hturns, ?_⟩
  rw [← hend, Matrix.col_mul_eq_mulVec_col, ← Matrix.mulVec_single_one, ← axis,
    pairing_preserved hf, pairing_axis_zero]
  exact (congrFun (pairings_eq_row turns) (1 : Fin 3)).symm

end

end Burau4.OrthogonalPath

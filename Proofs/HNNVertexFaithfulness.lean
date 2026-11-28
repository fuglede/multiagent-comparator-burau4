import Proofs.HNNVertexLift
import Proofs.MarkedPingPong
import Mathlib.GroupTheory.CoprodI
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The folding vertex subgroup acts faithfully on the quotient transverse to
its common axis. The proof uses the specialization `t = 1/2` and the 2-adic
norm on rational projective directions. -/
namespace Burau4.HNNVertex

open Matrix
open HNNVertexLift (QMat2 aTransverse cTransverse generator)
open scoped Pointwise

private abbrev Plane := {v : Fin 2 → ℚ // v ≠ 0}

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance : MulAction QMat2ˣ Plane where
  smul g v := ⟨g.val *ᵥ v.val, by
    intro hz
    have e := congrArg (fun v => g⁻¹.val *ᵥ v) hz
    have h := Units.inv_mul g
    exact v.property (by
      simpa [Matrix.mulVec_mulVec, h] using e)⟩
  one_smul v := by
    apply Subtype.ext
    exact Matrix.one_mulVec v.val
  mul_smul g h v := Subtype.ext (Matrix.mulVec_mulVec v.val g.val h.val).symm

private theorem smul_val (g : QMat2ˣ) (v : Plane) (i : Fin 2) :
    (g • v).val i = (g.val *ᵥ v.val) i := rfl

private def y (v : Plane) : ℚ := v.val 0
private def z (v : Plane) : ℚ := v.val 1
private def aForm (v : Plane) : ℚ := z v - (1/3) * y v
private def dForm (v : Plane) : ℚ := z v - (4/3) * y v
private def mForm (v : Plane) : ℚ := z v - (8/9) * y v

private theorem nonzero_plane {v : Plane} (hy : y v = 0) (hz : z v = 0) : False := by
  apply v.property
  funext i
  fin_cases i
  · exact hy
  · exact hz

private theorem norm_pos {x : ℚ} (h : x ≠ 0) : 0 < padicNorm 2 x :=
  lt_of_le_of_ne (padicNorm.nonneg x) (padicNorm.ne_zero h).symm

private theorem norm_pair_pos {x y : ℚ} (h : x ≠ 0 ∨ y ≠ 0) : 0 < max (padicNorm 2 x) (padicNorm 2 y) := by
  rcases h with h | h
  · exact (norm_pos h).trans_le (le_max_left _ _)
  · exact (norm_pos h).trans_le (le_max_right _ _)

private theorem a_pair_pos (v : Plane) : 0 < max (padicNorm 2 (y v)) (padicNorm 2 (aForm v)) := by
  apply norm_pair_pos
  by_contra h
  push Not at h
  exact nonzero_plane h.1 (by simpa [aForm, h.1] using h.2)

private theorem c_pair_pos (v : Plane) : 0 < max (padicNorm 2 (dForm v)) (padicNorm 2 (mForm v)) := by
  apply norm_pair_pos
  by_contra h
  push Not at h
  have hd := h.1
  have hm := h.2
  unfold dForm at hd
  unfold mForm at hm
  exact nonzero_plane (by linarith) (by linarith)

private theorem norm_two : padicNorm 2 2 = 1/2 := by
  simpa using (padicNorm.padicNorm_p (p := 2) (by decide))

private theorem norm_half : padicNorm 2 (1/2) = 2 := by
  rw [padicNorm.div, padicNorm.one, norm_two]
  norm_num

private theorem norm_third : padicNorm 2 (1/3) = 1 := by
  have h : padicNorm 2 3 = 1 := by simpa using (padicNorm.int_eq_one_iff (p := 2) 3).mpr (by decide)
  rw [padicNorm.div, padicNorm.one, h, div_one]

private theorem norm_rd : padicNorm 2 (4/3) = 1/4 := by
  have h4 : padicNorm 2 4 = 1/4 := by
    rw [show (4 : ℚ) = 2 * 2 by norm_num, padicNorm.mul, norm_two]
    norm_num
  have h3 : padicNorm 2 3 = 1 := by simpa using (padicNorm.int_eq_one_iff (p := 2) 3).mpr (by decide)
  rw [padicNorm.div, h3, h4, div_one]

private theorem norm_rm : padicNorm 2 (8/9) = 1/8 := by
  have h8 : padicNorm 2 8 = 1/8 := by
    rw [show (8 : ℚ) = 2 * (2 * 2) by norm_num, padicNorm.mul, padicNorm.mul, norm_two]
    norm_num
  have h9 : padicNorm 2 9 = 1 := by simpa using (padicNorm.int_eq_one_iff (p := 2) 9).mpr (by decide)
  rw [padicNorm.div, h9, h8, div_one]

private theorem norm_sub_lt_right {x d : ℚ} (h : padicNorm 2 d < padicNorm 2 x) : padicNorm 2 (x - d) = padicNorm 2 x := by
  rw [sub_eq_add_neg, padicNorm.add_eq_max_of_ne, padicNorm.neg, max_eq_left h.le]
  simpa using h.ne.symm

private theorem norm_sub_lt_left {x d : ℚ} (h : padicNorm 2 x < padicNorm 2 d) : padicNorm 2 (x - d) = padicNorm 2 d := by
  rw [sub_eq_add_neg, padicNorm.add_eq_max_of_ne, padicNorm.neg, max_eq_right h.le]
  simpa using h.ne

private def X (i : Bool) : Set Plane := if i then
  {v | padicNorm 2 (mForm v) < padicNorm 2 (dForm v)} else {v | padicNorm 2 (y v) < padicNorm 2 (aForm v)}

private def Y (i : Bool) : Set Plane := if i then
  {v | padicNorm 2 (dForm v) < padicNorm 2 (mForm v)} else {v | padicNorm 2 (aForm v) < padicNorm 2 (y v)}

private theorem outside_a_of_c (v : Plane) (h : padicNorm 2 (dForm v) ≠ padicNorm 2 (mForm v)) :
    padicNorm 2 (aForm v) = padicNorm 2 (y v) := by
  have hz : padicNorm 2 (z v) ≤ (1/4) * padicNorm 2 (y v) := by
    by_contra hl
    push Not at hl
    have hd : padicNorm 2 ((4/3) * y v) < padicNorm 2 (z v) := by
      rw [padicNorm.mul, norm_rd]
      exact hl
    have hm : padicNorm 2 ((8/9) * y v) < padicNorm 2 (z v) := by
      rw [padicNorm.mul, norm_rm]
      linarith [padicNorm.nonneg (p := 2) (y v)]
    exact h ((norm_sub_lt_right hd).trans (norm_sub_lt_right hm).symm)
  have hy : y v ≠ 0 := by
    intro h0
    have h0z : padicNorm 2 (z v) ≤ 0 := by
      simpa only [h0, padicNorm.zero, mul_zero] using hz
    exact nonzero_plane h0 (padicNorm.zero_of_padicNorm_eq_zero
      (le_antisymm h0z (padicNorm.nonneg _)))
  have hyl : padicNorm 2 (z v) < padicNorm 2 ((1/3) * y v) := by
    rw [padicNorm.mul, norm_third, one_mul]
    linarith [norm_pos hy]
  rw [aForm, norm_sub_lt_left hyl, padicNorm.mul, norm_third, one_mul]

private theorem X_nonempty (i : Bool) : (X i).Nonempty := by
  cases i
  · let v : Plane := ⟨![0, 1], fun e => (by decide : (1 : ℚ) ≠ 0) (congrFun e 1)⟩
    refine ⟨v, ?_⟩
    change padicNorm 2 0 < padicNorm 2 (1 - (1/3)*0)
    simp
  · let v : Plane := ⟨![1, 8/9], fun e => (by decide : (1 : ℚ) ≠ 0) (congrFun e 0)⟩
    refine ⟨v, ?_⟩
    change padicNorm 2 (8/9 - (8/9)*1) < padicNorm 2 (8/9 - (4/3)*1)
    simpa using norm_pos (show (8/9 - 4/3 : ℚ) ≠ 0 by norm_num)

private theorem different_generators : Disjoint (X false ∪ Y false) (X true ∪ Y true) := by
  refine Set.disjoint_left.mpr ?_
  intro v ha hc
  have hac : padicNorm 2 (aForm v) ≠ padicNorm 2 (y v) := by
    rcases ha with he | he
    · exact (ne_of_lt he).symm
    · exact ne_of_lt he
  have hdc : padicNorm 2 (dForm v) ≠ padicNorm 2 (mForm v) := by
    rcases hc with he | he
    · exact (ne_of_lt he).symm
    · exact ne_of_lt he
  exact hac (outside_a_of_c v hdc)

private theorem different_X : Pairwise (fun i j : Bool => Disjoint (X i) (X j)) := by
  intro i j h
  cases i <;> cases j
  · exact (h rfl).elim
  · exact different_generators.mono Set.subset_union_left Set.subset_union_left
  · exact different_generators.symm.mono Set.subset_union_left Set.subset_union_left
  · exact (h rfl).elim

private theorem different_Y : Pairwise (fun i j : Bool => Disjoint (Y i) (Y j)) := by
  intro i j h
  cases i <;> cases j
  · exact (h rfl).elim
  · exact different_generators.mono Set.subset_union_right Set.subset_union_right
  · exact different_generators.symm.mono Set.subset_union_right Set.subset_union_right
  · exact (h rfl).elim

private theorem different_XY (i j : Bool) : Disjoint (X i) (Y j) := by
  cases i <;> cases j
  · refine Set.disjoint_left.mpr ?_
    intro v hx hy
    change padicNorm 2 (y v) < padicNorm 2 (aForm v) at hx
    exact lt_asymm hx hy
  · exact different_generators.mono Set.subset_union_left Set.subset_union_right
  · exact different_generators.symm.mono Set.subset_union_left Set.subset_union_right
  · refine Set.disjoint_left.mpr ?_
    intro v hx hy
    change padicNorm 2 (mForm v) < padicNorm 2 (dForm v) at hx
    exact lt_asymm hx hy

private theorem a_y (v : Plane) : y (aTransverse • v) = y v := by
  simp [y, aTransverse, smul_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem ai_y (v : Plane) : y (aTransverse⁻¹ • v) = y v := by
  simp [y, aTransverse, smul_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem a_form (v : Plane) : aForm (aTransverse • v) = -(1/2) * aForm v := by
  simp [aForm, z, y, aTransverse, smul_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem ai_form (v : Plane) : aForm (aTransverse⁻¹ • v) = -2 * aForm v := by
  simp [aForm, z, y, aTransverse, smul_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem c_d (v : Plane) : dForm (cTransverse • v) = dForm v := by
  simp [dForm, z, y, cTransverse, smul_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem ci_d (v : Plane) : dForm (cTransverse⁻¹ • v) = dForm v := by
  simp [dForm, z, y, cTransverse, smul_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem c_m (v : Plane) : mForm (cTransverse • v) = -2 * mForm v := by
  simp [mForm, z, y, cTransverse, smul_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem ci_m (v : Plane) : mForm (cTransverse⁻¹ • v) = -(1/2) * mForm v := by
  simp [mForm, z, y, cTransverse, smul_val, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem maps_to_X (i : Bool) : generator i • (Y i)ᶜ ⊆ X i := by
  rintro _ ⟨v, h, rfl⟩
  cases i
  · have h0 : padicNorm 2 (y v) ≤ padicNorm 2 (aForm v) := le_of_not_gt h
    have hpos : 0 < padicNorm 2 (aForm v) := by simpa [max_eq_right h0] using a_pair_pos v
    change padicNorm 2 (y (aTransverse • v)) < padicNorm 2 (aForm (aTransverse • v))
    rw [a_y, a_form, padicNorm.mul, padicNorm.neg, norm_half]
    linarith
  · have h0 : padicNorm 2 (mForm v) ≤ padicNorm 2 (dForm v) := le_of_not_gt h
    have hpos : 0 < padicNorm 2 (dForm v) := by simpa [max_eq_left h0] using c_pair_pos v
    change padicNorm 2 (mForm (cTransverse • v)) < padicNorm 2 (dForm (cTransverse • v))
    rw [c_m, c_d, padicNorm.mul, padicNorm.neg, norm_two]
    linarith

private theorem maps_to_Y (i : Bool) : (generator i)⁻¹ • (X i)ᶜ ⊆ Y i := by
  rintro _ ⟨v, h, rfl⟩
  cases i
  · have h0 : padicNorm 2 (aForm v) ≤ padicNorm 2 (y v) := le_of_not_gt h
    have hpos : 0 < padicNorm 2 (y v) := by simpa [max_eq_left h0] using a_pair_pos v
    change padicNorm 2 (aForm (aTransverse⁻¹ • v)) < padicNorm 2 (y (aTransverse⁻¹ • v))
    rw [ai_form, ai_y, padicNorm.mul, padicNorm.neg, norm_two]
    linarith
  · have h0 : padicNorm 2 (dForm v) ≤ padicNorm 2 (mForm v) := le_of_not_gt h
    have hpos : 0 < padicNorm 2 (mForm v) := by simpa [max_eq_right h0] using c_pair_pos v
    change padicNorm 2 (dForm (cTransverse⁻¹ • v)) < padicNorm 2 (mForm (cTransverse⁻¹ • v))
    rw [ci_d, ci_m, padicNorm.mul, padicNorm.neg, norm_half]
    linarith

/-- The transverse rational specialization acts faithfully. -/
theorem transverse_injective : Function.Injective (FreeGroup.lift generator) :=
  FreeGroup.injective_lift_of_ping_pong generator X Y X_nonempty different_X different_Y
    different_XY maps_to_X maps_to_Y

/-- The integral representation is injective on the HNN vertex generators. -/
theorem integral_vertex_injective :
    Function.Injective ((rho.comp foldFree).comp FoldingHNN.vertexEmbedding) :=
  HNNVertexLift.integral_vertex_injective transverse_injective

/-- The integral representation is injective on the entire HNN vertex subgroup. -/
theorem integral_vertex_injOn :
    Set.InjOn (rho.comp foldFree) (FoldingHNN.vertexEmbedding.range : Set FoldingHNN.F) :=
  HNNVertexLift.integral_vertex_injOn transverse_injective

/-- Representatives of the two transverse projective directions adjacent to
the base vertex. The labels correspond to the vertex generators. -/
def edgeVector (i : Bool) : Fin 2 → ℚ := if i then ![1, 4/3] else ![0, 1]

private def edgePoint (i : Bool) : Plane := ⟨edgeVector i, by
  intro he
  cases i
  · have e := congrFun he (1 : Fin 2)
    norm_num [edgeVector] at e
  · have e := congrFun he (0 : Fin 2)
    norm_num [edgeVector] at e⟩

private def edgeRay (i : Bool) : Set Plane :=
  {v | ∃ k : ℚ, k ≠ 0 ∧ v.val = k • edgeVector i}

private theorem edgePoint_mem_ray (i : Bool) : edgePoint i ∈ edgeRay i :=
  ⟨1, one_ne_zero, (one_smul ℚ (edgeVector i)).symm⟩

private def signedDomain (l : Bool × Bool) : Set Plane := if l.2 then X l.1 else Y l.1

private theorem signedDomain_disjoint :
    Pairwise (fun l m => Disjoint (signedDomain l) (signedDomain m)) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ hne
  cases r <;> cases s
  · exact different_Y (fun e => hne (Prod.ext e rfl))
  · exact (different_XY j i).symm
  · exact different_XY i j
  · exact different_X (fun e => hne (Prod.ext e rfl))

private theorem signedDomain_step (l : Bool × Bool) (v : Plane)
    (hv : v ∉ signedDomain (MarkedPingPong.opposite l)) :
    MarkedPingPong.signed generator l • v ∈ signedDomain l := by
  obtain ⟨i,s⟩ := l
  cases s
  · exact maps_to_Y i ⟨v,hv,rfl⟩
  · exact maps_to_X i ⟨v,hv,rfl⟩

private theorem edgeRay_mem_domain (i : Bool) :
    edgeRay i ⊆ signedDomain (i,false) ∪ signedDomain (i,true) := by
  rintro v ⟨k,hk,he⟩
  have h0 := congrFun he (0 : Fin 2)
  have h1 := congrFun he (1 : Fin 2)
  cases i
  · right
    change padicNorm 2 (y v) < padicNorm 2 (aForm v)
    have hy : y v = 0 := by simpa [y, edgeVector, Pi.smul_apply, smul_eq_mul] using h0
    have hz : z v = k := by simpa [z, edgeVector, Pi.smul_apply, smul_eq_mul] using h1
    simpa [aForm, hy, hz] using norm_pos hk
  · left
    change padicNorm 2 (dForm v) < padicNorm 2 (mForm v)
    have hy : y v = k := by simpa [y, edgeVector, Pi.smul_apply, smul_eq_mul] using h0
    have hz : z v = k * (4/3) := by simpa [z, edgeVector, Pi.smul_apply, smul_eq_mul] using h1
    have hd : dForm v = 0 := by rw [dForm, hy, hz]; ring
    have hm : mForm v = (4/9) * k := by rw [mForm, hy, hz]; ring
    rw [hd, hm, padicNorm.zero]
    exact norm_pos (mul_ne_zero (by norm_num) hk)

private theorem edgeRay_preserve (i s : Bool) (v : Plane) (hv : v ∈ edgeRay i) :
    MarkedPingPong.signed generator (i,s) • v ∈ edgeRay i := by
  obtain ⟨k,hk,he⟩ := hv
  have h0 := congrFun he (0 : Fin 2)
  have h1 := congrFun he (1 : Fin 2)
  refine ⟨(if i = s then -2 else -1/2) * k, mul_ne_zero (by split_ifs <;> norm_num) hk, ?_⟩
  funext j
  fin_cases j <;> cases i <;> cases s <;>
    simp [MarkedPingPong.signed, generator, aTransverse, cTransverse, smul_val, edgeVector,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem edgePingPong : MarkedPingPong.Data generator signedDomain edgeRay :=
  ⟨signedDomain_disjoint, signedDomain_step, edgeRay_mem_domain, edgeRay_preserve⟩

/-- An edge direction can reach a marked edge direction exactly by a power
of its own generator. In particular the two projective orbits are disjoint. -/
theorem projective_edge_orbit_iff (i j : Bool) (w : FoldingHNN.F) :
    (∃ k : ℚ, k ≠ 0 ∧ (FreeGroup.lift generator w).val *ᵥ edgeVector i = k • edgeVector j) ↔
      i = j ∧ w ∈ Subgroup.zpowers (FreeGroup.of i) := by
  exact edgePingPong.marked_orbit_iff (edgePoint_mem_ray i) w

/-- The two marked transverse projective directions have disjoint orbits. -/
theorem projective_edge_distinct_orbits (u v : FoldingHNN.F) :
    ¬ ∃ k : ℚ, k ≠ 0 ∧
      (FreeGroup.lift generator u).val *ᵥ edgeVector false =
        k • ((FreeGroup.lift generator v).val *ᵥ edgeVector true) := by
  rintro ⟨k,hk,he⟩
  let f := FreeGroup.lift generator
  change (f u).val *ᵥ edgeVector false = k • ((f v).val *ᵥ edgeVector true) at he
  have e := congrArg (fun x : Fin 2 → ℚ => (f v)⁻¹.val *ᵥ x) he
  change (f v)⁻¹.val *ᵥ ((f u).val *ᵥ edgeVector false) =
    (f v)⁻¹.val *ᵥ (k • ((f v).val *ᵥ edgeVector true)) at e
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    ← Units.val_mul, inv_mul_cancel, map_one, Units.val_one, Matrix.one_mulVec,
    ← map_inv, ← map_mul] at e
  exact Bool.false_ne_true ((projective_edge_orbit_iff false true (v⁻¹ * u)).mp ⟨k,hk,e⟩).1


end Burau4.HNNVertex

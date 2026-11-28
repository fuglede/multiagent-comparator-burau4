import Proofs.StableLetterBound
import Proofs.OrthogonalPath

/-! A Britton normal form for the difference of a folding word and its shear. -/

namespace Burau4.FoldingHNN

open SingleEntry (shear)
open scoped Pointwise

private abbrev Step := ℤˣ × F
private abbrev Rule (x y : Step) : Prop :=
  x.2 ∈ HNNExtension.toSubgroup cEdge aEdge x.1 → x.1 = y.1

private def value (x : Step) : F := c ^ (x.1 : ℤ) * vertexEmbedding x.2
private def values (steps : List Step) : F := (steps.map value).prod

private theorem reduced_value (w : StableReducedWord) :
    toFree (w.prod edgeEquiv) = vertexEmbedding w.head * values w.toList := by
  simp [HNNExtension.NormalWord.ReducedWord.prod, map_list_prod, List.map_map,
    values, Function.comp_def]
  rfl

/-- The vertex factor that remains after cancelling a stable letter
against its sheared inverse. Here `c` in the vertex group maps to
`b⁻¹ a b` under `vertexEmbedding`. -/
private def axis (e : ℤˣ) : F := if e = 1 then a else c⁻¹

private theorem shear_vertex (h : F) : shear (vertexEmbedding h) = vertexEmbedding h := by
  have he : shear.comp vertexEmbedding = vertexEmbedding := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [a, c, shear, vertexEmbedding]
  exact DFunLike.congr_fun he h

/-- The word obtained by multiplying by the inverse of its shear. -/
def shearDifference (w : F) : F := w * (shear w)⁻¹

private theorem difference_mul (u v : F) :
    shearDifference (u * v) = u * shearDifference v * u⁻¹ * shearDifference u := by
  simp only [shearDifference, map_mul, mul_inv_rev]
  group

private theorem difference_vertex (h : F) : shearDifference (vertexEmbedding h) = 1 := by
  simp [shearDifference, shear_vertex]

private theorem difference_stable (e : ℤˣ) :
    shearDifference (c ^ (e : ℤ)) = vertexEmbedding (axis e) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [axis, shearDifference, a, c, shear, vertexEmbedding]

private theorem difference_value (x : Step) : shearDifference (value x) = vertexEmbedding (axis x.1) := by
  rw [value, difference_mul, difference_vertex, mul_one, mul_inv_cancel, one_mul,
    difference_stable]

private theorem difference_head (x : Step) (w : F) :
    shearDifference (value x * w) =
      value x * shearDifference w * (vertexEmbedding x.2)⁻¹ *
        c ^ (↑(-x.1) : ℤ) * vertexEmbedding (axis x.1) := by
  rw [difference_mul, difference_value]
  simp [value, mul_inv_rev, zpow_neg, mul_assoc]

private def exponent (i : Bool) : F →* Multiplicative ℤ :=
  FreeGroup.lift fun j => if i = j then Multiplicative.ofAdd 1 else 1

private theorem generator_conjugate_mem {h : F} {i j : Bool}
    (hp : h * FreeGroup.of i * h⁻¹ ∈ Subgroup.zpowers (FreeGroup.of j)) :
    i = j ∧ h ∈ Subgroup.zpowers (FreeGroup.of i) := by
  obtain ⟨k, hk⟩ := hp
  have hm : exponent i (FreeGroup.of j) ^ k = exponent i (FreeGroup.of i) := by
    have e := congrArg (exponent i) hk
    simpa [mul_assoc, mul_comm, mul_left_comm] using e
  have hij : i = j := by
    by_contra hn
    simp [exponent, hn] at hm
    have hz := congrArg Multiplicative.toAdd hm
    change (0 : ℤ) = 1 at hz
    omega
  subst j
  have hki : k = 1 := by
    have hz := congrArg Multiplicative.toAdd hm
    simpa [exponent] using hz
  change (FreeGroup.of i : F) ^ k = h * FreeGroup.of i * h⁻¹ at hk
  rw [hki, zpow_one] at hk
  refine ⟨rfl, FreeGroup.commute_of_iff.mp ?_⟩
  apply Commute.symm
  change h * FreeGroup.of i = FreeGroup.of i * h
  calc
    _ = (h * FreeGroup.of i * h⁻¹) * h := by group
    _ = _ := by rw [← hk]

private theorem inverse_generator_conjugate_mem {h : F} {i j : Bool}
    (hp : h * (FreeGroup.of i)⁻¹ * h⁻¹ ∈ Subgroup.zpowers (FreeGroup.of j)) :
    i = j ∧ h ∈ Subgroup.zpowers (FreeGroup.of i) := by
  apply generator_conjugate_mem (j := j)
  exact (Subgroup.zpowers _).inv_mem_iff.mp (by
    simpa [mul_inv_rev, mul_assoc] using hp)

private theorem middle_outside (x y : Step) (hxy : Rule x y) :
    x.2 * axis y.1 * x.2⁻¹ ∉ HNNExtension.toSubgroup cEdge aEdge x.1 := by
  rcases x with ⟨e,h⟩
  rcases y with ⟨f,g⟩
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    rcases Int.units_eq_one_or f with rfl | rfl
  · intro hp
    have e := (generator_conjugate_mem (h := h) (i := false) (j := true)
      (by simpa [axis, a, c, aEdge, cEdge] using hp)).1
    simp at e
  · intro hp
    have e := hxy (inverse_generator_conjugate_mem (h := h) (i := true) (j := true)
      (by simpa [axis, c, cEdge] using hp)).2
    exact (by decide : (1 : ℤˣ) ≠ -1) e
  · intro hp
    have e := hxy (generator_conjugate_mem (h := h) (i := false) (j := false)
      (by simpa [axis, a, aEdge] using hp)).2
    exact (by decide : (-1 : ℤˣ) ≠ 1) e
  · intro hp
    have e := (inverse_generator_conjugate_mem (h := h) (i := true) (j := false)
      (by simpa [axis, a, c, aEdge, cEdge] using hp)).1
    simp at e

private theorem axis_mem (e : ℤˣ) :
    axis e ∈ HNNExtension.toSubgroup cEdge aEdge (-e) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [axis, inv_mem_iff, Subgroup.mem_zpowers]

/-- The stable factors of the difference, before its final inverse step. -/
private def differenceCore (x y : Step) : List Step → List Step
  | [] => [(x.1, x.2 * axis y.1 * x.2⁻¹)]
  | z :: tail =>
      (x.1, x.2) :: differenceCore y z tail ++ [(-y.1, axis y.1 * x.2⁻¹)]

private theorem core_first (x y : Step) (tail : List Step) :
    (differenceCore x y tail).head?.map Prod.fst = some x.1 := by
  cases tail <;> rfl

private theorem core_nonempty (x y : Step) (tail : List Step) :
    differenceCore x y tail ≠ [] := by
  cases tail <;> simp [differenceCore]

private theorem reverse_rule (x y : Step) (hxy : Rule x y) (v : F) :
    Rule (-y.1, axis y.1 * x.2⁻¹) (-x.1, v) := by
  intro h
  by_contra hne
  have e : -y.1 = x.1 := by
    rcases Int.units_eq_one_or x.1 with hx | hx <;>
      rcases Int.units_eq_one_or y.1 with hy | hy <;> simp_all
  have hm := (mul_mem_cancel_left (axis_mem y.1)).mp h
  rw [e, inv_mem_iff] at hm
  exact hne (congrArg Neg.neg (hxy hm).symm)

private theorem core_chain (x y : Step) (tail : List Step)
    (h : (x :: y :: tail).IsChain Rule) (v : F) :
    (differenceCore x y tail ++ [(-x.1,v)]).IsChain Rule := by
  induction tail generalizing x y v with
  | nil =>
    simp only [differenceCore, List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.IsChain.singleton, and_true]
    exact fun hp => (middle_outside x y (List.isChain_cons_cons.mp h).1 hp).elim
  | cons z tail ih =>
    have hxy := (List.isChain_cons_cons.mp h).1
    have hyz := (List.isChain_cons_cons.mp h).2
    let middle := differenceCore y z tail ++ [(-y.1, axis y.1 * x.2⁻¹)]
    have hmid : middle.IsChain Rule := ih y z hyz _
    have hfirst : ((x.1,x.2) :: middle).IsChain Rule := by
      refine List.isChain_cons.mpr ⟨?_, hmid⟩
      intro p hp
      have he : p.1 = y.1 := by
        have hs := congrArg (Option.map Prod.fst) (Option.mem_def.mp hp)
        rw [show middle.head? = (differenceCore y z tail).head? by
          exact List.head?_append_of_ne_nil _ (core_nonempty y z tail), core_first] at hs
        simpa using Option.some_inj.mp hs.symm
      change Rule x p
      exact fun hm => (hxy hm).trans he.symm
    change (((x.1,x.2) :: middle) ++ [(-x.1,v)]).IsChain Rule
    apply hfirst.append (List.IsChain.singleton _)
    intro l hl r hr
    have hlast : (((x.1,x.2) :: middle) : List Step).getLast? =
        some (-y.1, axis y.1 * x.2⁻¹) := by
      change (((x.1,x.2) :: differenceCore y z tail) ++ [(-y.1, axis y.1 * x.2⁻¹)]).getLast? = _
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have hl' : (-y.1, axis y.1 * x.2⁻¹) = l := by simpa [hlast] using hl
    have hr' : (-x.1,v) = r := by simpa using hr
    rw [← hl', ← hr']
    exact reverse_rule x y hxy v

@[simp] private theorem values_nil : values [] = 1 := rfl

@[simp] private theorem values_cons (x : Step) (l : List Step) :
    values (x :: l) = value x * values l := rfl

@[simp] private theorem values_singleton (x : Step) : values [x] = value x := by
  simp

private theorem values_append (l r : List Step) :
    values (l ++ r) = values l * values r := by
  simp [values, List.prod_append]

private theorem values_core (x y : Step) (tail : List Step) :
    values (differenceCore x y tail) =
      value x * shearDifference (values (y :: tail)) * (vertexEmbedding x.2)⁻¹ := by
  induction tail generalizing x y with
  | nil =>
    rw [differenceCore, values_singleton, values_singleton, difference_value]
    simp [value, map_mul, mul_assoc]
  | cons z tail ih =>
    change values ((x.1,x.2)::(differenceCore y z tail ++ [(-y.1, axis y.1 * x.2⁻¹)])) = _
    rw [values_cons, values_append, values_singleton, ih y z, values_cons y (z :: tail),
      difference_head]
    simp [value, map_mul, mul_assoc]

private theorem difference_word (x y : Step) (tail : List Step) :
    shearDifference (values (x :: y :: tail)) =
      values (differenceCore x y tail ++ [(-x.1, axis x.1)]) := by
  rw [values_cons, difference_head, values_append, values_singleton, values_core]
  simp [value, mul_assoc]

/-- The shear difference is a vertex element exactly when the reduced
word uses at most one stable letter. -/
theorem shear_difference_mem_vertex_iff (w : StableReducedWord) :
    shearDifference (toFree (w.prod edgeEquiv)) ∈ H ↔ w.toList.length ≤ 1 := by
  rcases w with ⟨head, steps, chain⟩
  rw [reduced_value, difference_mul, difference_vertex, mul_one]
  change vertexEmbedding head * shearDifference (values steps) * (vertexEmbedding head)⁻¹ ∈ H ↔
    steps.length ≤ 1
  have hh : vertexEmbedding head ∈ H := ⟨head, rfl⟩
  rw [mul_mem_cancel_right (H.inv_mem hh), mul_mem_cancel_left hh]
  cases steps with
  | nil => simp [values, shearDifference]
  | cons x steps =>
    cases steps with
    | nil =>
      simp [difference_value]
    | cons y tail =>
      have hlen : ¬ (x :: y :: tail).length ≤ 1 := by simp
      simp only [hlen, iff_false]
      rw [difference_word]
      let v : StableReducedWord :=
        ⟨1, differenceCore x y tail ++ [(-x.1, axis x.1)], core_chain x y tail chain _⟩
      have hn : v.toList ≠ [] := by simp [v]
      simpa only [reduced_value, v, map_one, one_mul] using nonvertex_of_nonempty v hn

private theorem exists_reduced_value (w : F) : ∃ r : StableReducedWord,
    toFree (r.prod edgeEquiv) = w := by
  obtain ⟨d⟩ := HNNExtension.NormalWord.TransversalPair.nonempty F cEdge aEdge
  let e := HNNExtension.NormalWord.equiv edgeEquiv d
  refine ⟨(e (fromFree w)).toReducedWord, ?_⟩
  change toFree (e.symm (e (fromFree w))) = w
  rw [e.symm_apply_apply]
  exact equivFree.apply_symm_apply w

private theorem axis_ne_one (e : ℤˣ) : axis e ≠ 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp [axis, a]
  · simp [axis, c]

/-- The shear fixes precisely the folded HNN vertex group. -/
theorem shear_fixed_iff_mem_vertex (w : F) : shear w = w ↔ w ∈ H := by
  constructor
  · intro hw
    obtain ⟨r, rfl⟩ := exists_reduced_value w
    have hdiff : shearDifference (toFree (r.prod edgeEquiv)) = 1 := by
      simp [shearDifference, hw]
    have hn := (shear_difference_mem_vertex_iff r).mp (by simp [hdiff])
    rcases r with ⟨h, l, chain⟩
    change l.length ≤ 1 at hn
    rw [reduced_value] at hdiff ⊢
    cases l with
    | nil =>
      simp [values]
    | cons x l =>
      have hlen : l.length + 1 ≤ 1 := hn
      have hnil : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      rw [values_singleton, difference_mul, difference_vertex, mul_one, difference_value] at hdiff
      have h := congrArg (fun g : F => (vertexEmbedding h)⁻¹ * g * vertexEmbedding h) hdiff
      have he : vertexEmbedding (axis x.1) = vertexEmbedding 1 := by
        simpa [mul_assoc] using h
      exact (axis_ne_one _ (vertexEmbedding_injective he)).elim
  · rintro ⟨h, rfl⟩
    exact shear_vertex h

private theorem difference_mul_stable (w : F) :
    shearDifference (w * c) = w * a * (shear w)⁻¹ := by
  simp [shearDifference, a, c, shear, _root_.mul_inv_rev]
  group

/-- The abstract third-pairing commutator is trivial precisely when the
shifted word has at most one stable letter. -/
theorem third_candidate_iff_short (w : F) (r : StableReducedWord)
    (h : toFree (r.prod edgeEquiv) = w * c) :
    SingleEntry.outerCandidateWord true w = 1 ↔ r.toList.length ≤ 1 := by
  rw [← shear_difference_mem_vertex_iff r, h, ← shear_fixed_iff_mem_vertex, difference_mul_stable]
  change shear (w * a * (shear w)⁻¹) * (w * a * (shear w)⁻¹)⁻¹ = 1 ↔ _
  exact mul_inv_eq_one

/-- Moving the first axis through the stable letter gives the third axis
with its prescribed Laurent scale. -/
theorem first_pairing_mul_stable (w : F) :
    SingleEntry.outerPairing false (foldFree (w * c)) =
      t * SingleEntry.outerPairing true (foldFree w) := by
  simp only [SingleEntry.outerPairing_eq_vecMul, Bool.false_eq_true, ↓reduceIte, map_mul,
    Units.val_mul, c, rho_foldFree_of, ← Matrix.vecMul_vecMul]
  simp [foldMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  ring

/-- Faithfulness is equivalent to nonorthogonality along every Britton
reduced path of length at least two. -/
theorem faithful_iff_long_path_pairing :
    Faithful ↔ ∀ r : StableReducedWord, 2 ≤ r.toList.length →
      SingleEntry.outerPairing false (foldFree (toFree (r.prod edgeEquiv))) ≠ 0 := by
  rw [SingleEntry.faithful_iff_third_pairing]
  constructor
  · intro test r hlen hz
    let w := toFree (r.prod edgeEquiv) * c⁻¹
    have he : toFree (r.prod edgeEquiv) = w * c := by simp [w, mul_assoc]
    rw [he, first_pairing_mul_stable] at hz
    have hn : t ≠ 0 := (LaurentPolynomial.isUnit_T (R := ℤ) 1).ne_zero
    have ht := test w ((mul_eq_zero.mp hz).resolve_left hn)
    have hl := (third_candidate_iff_short w r he).mp ht
    omega
  · intro test w hz
    obtain ⟨r, hr⟩ := exists_reduced_value (w * c)
    apply (third_candidate_iff_short w r hr).mpr
    by_contra h
    apply test r (by omega)
    rw [hr, first_pairing_mul_stable, hz, mul_zero]

open Matrix LaurentPolynomial

noncomputable section

private abbrev col (w : F) : Fin 3 → R := (NormalizedReflectionFrame.folded w).val.col 0
local notation "firstAxis" => OrthogonalPath.axis 0
local notation "secondAxis" => OrthogonalPath.axis 1
local notation "pair" => OrthogonalPath.pairing

private theorem col_one : col 1 = firstAxis := by
  change (NormalizedReflectionFrame.folded (1 : F)).val.col 0 = _
  rw [map_one, Units.val_one, ← Matrix.mulVec_single_one, Matrix.one_mulVec, OrthogonalPath.axis]

private theorem col_mul (w v : F) : col (w * v) = (NormalizedReflectionFrame.folded w).val *ᵥ col v := by
  change (NormalizedReflectionFrame.folded (w * v)).val.col 0 = _
  rw [map_mul, Units.val_mul, Matrix.col_mul_eq_mulVec_col]

private theorem col_eq_mulVec (w : F) : col w = (NormalizedReflectionFrame.folded w).val *ᵥ firstAxis := by
  rw [OrthogonalPath.axis, Matrix.mulVec_single_one]

private theorem col_vertex (h : F) : ∃ k : Rˣ,
    col (vertexEmbedding h) = (k : R) • firstAxis := by
  induction h using FreeGroup.induction_on with
  | one => exact ⟨1, by simp [col_one]⟩
  | of i =>
    cases i
    · have hu := (LaurentPolynomial.isUnit_T (R := ℤ) (-1)).neg
      exact ⟨hu.unit, by rw [IsUnit.unit_spec]; exact NormalizedReflectionFrame.axis_cols.1⟩
    · have hu := (LaurentPolynomial.isUnit_T (R := ℤ) 1).neg
      refine ⟨hu.unit, ?_⟩
      change col (vertexEmbedding c) = (hu.unit : R) • firstAxis
      rw [IsUnit.unit_spec, vertexEmbedding_c, mul_assoc, col_mul c⁻¹, col_mul a]
      have hc : col c = secondAxis := NormalizedReflectionFrame.stable_col_zero
      rw [hc, OrthogonalPath.axis, Matrix.mulVec_single_one]
      change (NormalizedReflectionFrame.folded c⁻¹).val *ᵥ
        (NormalizedReflectionFrame.folded (FreeGroup.of false)).val.col 1 = (-t) • firstAxis
      rw [NormalizedReflectionFrame.axis_cols.2, Matrix.mulVec_smul,
        ← OrthogonalPath.axis, ← hc, ← col_mul, inv_mul_cancel, col_one]
  | inv_of i hi =>
    obtain ⟨k, hk⟩ := hi
    refine ⟨k⁻¹, ?_⟩
    have e := congrArg (fun v => (NormalizedReflectionFrame.folded
      (vertexEmbedding (FreeGroup.of i)⁻¹)).val *ᵥ v) hk
    simp only [← col_mul, ← map_mul, inv_mul_cancel, map_one, col_one, Matrix.mulVec_smul,
      ← col_eq_mulVec] at e
    rw [e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  | mul u v hu hv =>
    obtain ⟨i, hi⟩ := hu
    obtain ⟨j, hj⟩ := hv
    refine ⟨j * i, ?_⟩
    rw [map_mul, col_mul, hj, Matrix.mulVec_smul, ← col_eq_mulVec, hi, smul_smul, Units.val_mul]

private theorem first_stable_entry (e : ℤˣ) : col (c ^ (e : ℤ)) 0 = 0 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · change col (c ^ (1 : ℤ)) 0 = 0
    rw [zpow_one]
    change ((NormalizedReflectionFrame.folded (FreeGroup.of true)).val.col 0) 0 = 0
    rw [NormalizedReflectionFrame.stable_col_zero]
    simp
  · change col (c ^ (-1 : ℤ)) 0 = 0
    simpa [Matrix.col, c] using NormalizedReflectionFrame.stable_inv_entry_zero

private theorem col_norm (w : F) : pair (col w) (col w) = 1 := by
  rw [col_eq_mulVec, OrthogonalPath.pairing_preserved (NormalizedReflectionFrame.folded_isometry w),
    OrthogonalPath.pairing_axis_zero, OrthogonalPath.axis, Pi.single_eq_same]

private theorem col_step_pairing (w : F) (x : Step) : pair (col w) (col (w * value x)) = 0 := by
  obtain ⟨k, hk⟩ := col_vertex x.2
  rw [col_eq_mulVec w, col_mul, OrthogonalPath.pairing_preserved
    (NormalizedReflectionFrame.folded_isometry w), OrthogonalPath.pairing_axis_zero,
    value, col_mul, hk, Matrix.mulVec_smul, ← col_eq_mulVec]
  change (k : R) * col (c ^ (x.1 : ℤ)) 0 = 0
  rw [first_stable_entry, mul_zero]

private def pathAxes (w : F) : List Step → List (Fin 3 → R)
  | [] => []
  | x :: l => col (w * value x) :: pathAxes (w * value x) l

private theorem pathAxes_length (w : F) (l : List Step) : (pathAxes w l).length = l.length := by
  induction l generalizing w with
  | nil => rfl
  | cons x l ih => simp [pathAxes, ih]

private theorem pathAxes_norm (w : F) (l : List Step) : ∀ v ∈ pathAxes w l, pair v v = 1 := by
  induction l generalizing w with
  | nil => simp [pathAxes]
  | cons x l ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact col_norm _
    · exact ih _ _ hv

private theorem pathAxes_orthogonal (w : F) (l : List Step) :
    (col w :: pathAxes w l).IsChain fun u v => pair u v = 0 := by
  induction l generalizing w with
  | nil => simp [pathAxes]
  | cons x l ih => exact List.isChain_cons_cons.mpr ⟨col_step_pairing w x, ih _⟩

private theorem pathAxes_endpoint (w : F) (l : List Step) :
    (pathAxes w l).getLastD (col w) = col (w * values l) := by
  induction l generalizing w with
  | nil => simp [pathAxes, values]
  | cons x l ih =>
    change (col (w * value x) :: pathAxes (w * value x) l).getLastD (col w) = _
    have he : ∀ (v : Fin 3 → R) (tl : List (Fin 3 → R)) (d : Fin 3 → R),
        (v :: tl).getLastD d = tl.getLastD v := by
      intro v tl d
      cases tl <;> rfl
    rw [he, ih]
    simp [values, mul_assoc]

private theorem normalized_pairing_eq_zero_iff (w : F) :
    SingleEntry.outerPairing false (foldFree w) = 0 ↔ pair firstAxis (col w) = 0 := by
  have hn : 1 + t ≠ 0 := by
    intro h
    have e := congrArg (eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
    norm_num [t, eval₂_T] at e
  rw [OrthogonalPath.first_pairing_eq, OrthogonalPath.pairing_axis_zero, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr hn)]
  rfl

/-- The first pairing along any nonempty Britton-reduced path is
computed by the Laurent recurrence for its actual norm-one turns.
The initial edge accounts for one more stable letter than turn. -/
theorem reduced_path_pairing (r : StableReducedWord) (hpos : 0 < r.toList.length) :
    ∃ turns : List (R × R), turns.length + 1 = r.toList.length ∧
      (∀ p ∈ turns, LaurentNorm.scalar p.1 + LaurentNorm.s * LaurentNorm.scalar p.2 = 1) ∧
      (SingleEntry.outerPairing false (foldFree (toFree (r.prod edgeEquiv))) = 0 ↔
        OrthogonalPath.pairings turns 1 = 0) := by
  rcases r with ⟨h, l, chain⟩
  change 0 < l.length at hpos
  cases l with
  | nil => simp at hpos
  | cons x l =>
    let g := vertexEmbedding h
    let w := g * value x
    have hnorm := col_norm (value x)
    have horth : pair firstAxis (col (value x)) = 0 := by
      simpa only [col_one, one_mul] using col_step_pairing 1 x
    obtain ⟨E, hE, h₀, h₁⟩ := OrthogonalPath.initial_edge (col (value x)) hnorm horth
    let E' := NormalizedReflectionFrame.folded g * E
    have hE' := NormalizedReflectionFrame.isometries.mul_mem
      (NormalizedReflectionFrame.folded_isometry g) hE
    have hstart : E'.val.col 0 = col g := by
      dsimp only [E']
      rw [Units.val_mul, Matrix.col_mul_eq_mulVec_col, h₀, ← col_eq_mulVec]
    have hnext : E'.val.col 1 = col w := by
      dsimp only [E']
      rw [Units.val_mul, Matrix.col_mul_eq_mulVec_col, h₁, ← col_mul]
    obtain ⟨turns, hlen, hn, hp⟩ := OrthogonalPath.realize_pairing E' hE' (pathAxes w l)
      (pathAxes_norm w l) (by rw [hnext]; exact pathAxes_orthogonal w l)
    refine ⟨turns, by rw [hlen, pathAxes_length]; rfl, hn, ?_⟩
    rw [hstart, hnext, pathAxes_endpoint] at hp
    rw [normalized_pairing_eq_zero_iff, reduced_value]
    change pair firstAxis (col (g * values (x :: l))) = 0 ↔ _
    have hw : w * values l = g * values (x :: l) := by simp [w, values, mul_assoc]
    rw [hw] at hp
    obtain ⟨k, hphase⟩ := col_vertex h
    change col g = (k : R) • firstAxis at hphase
    rw [hphase] at hp
    have hs (v : Fin 3 → R) : pair ((k : R) • firstAxis) v =
        invert (k : R) * pair firstAxis v := by
      simp [OrthogonalPath.pairing, OrthogonalPath.axis, dotProduct, Pi.single_apply,
        Fin.sum_univ_three]
    rw [hs] at hp
    have hk : invert (k : R) ≠ 0 := by
      intro e
      apply Units.ne_zero k
      apply invert.injective
      simpa only [map_zero] using e
    rw [← hp, mul_eq_zero, or_iff_right hk]

/-- An additional orthogonal first-axis pairing requires signed stable
exponent one or minus one. This test uses the normalized first entry. -/
theorem stable_exponent_eq_one_or_neg_of_pairing_zero (w : F)
    (hz : SingleEntry.outerPairing false (foldFree w) = 0) :
    (NormalizedReflectionFrame.stableExponent w).toAdd = 1 ∨
      (NormalizedReflectionFrame.stableExponent w).toAdd = -1 := by
  have hp := (normalized_pairing_eq_zero_iff w).mp hz
  rw [OrthogonalPath.pairing_axis_zero] at hp
  have e := congrFun (NormalizedReflectionFrame.first_col_atMinus w) (0 : Fin 3)
  let n := (NormalizedReflectionFrame.stableExponent w).toAdd
  change NormalizedReflectionFrame.atMinus (col w 0) = 1 - n^2 at e
  rw [hp, map_zero] at e
  have hn : (n - 1) * (n + 1) = 0 := by linarith only [e, show (n-1)*(n+1) = n^2-1 by ring]
  rcases mul_eq_zero.mp hn with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- A Britton-reduced path of positive even length cannot close by an
orthogonal edge. -/
theorem first_pairing_ne_zero_of_even_path (r : StableReducedWord)
    (hpos : 0 < r.toList.length) (he : Even r.toList.length) :
    SingleEntry.outerPairing false (foldFree (toFree (r.prod edgeEquiv))) ≠ 0 := by
  obtain ⟨turns, hlen, hn, hp⟩ := reduced_path_pairing r hpos
  intro hz
  exact OrthogonalPath.endpoint_ne_zero_of_even_edges turns (hlen ▸ he) hn (hp.mp hz)

end

end Burau4.FoldingHNN

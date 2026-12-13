import Proofs.QuaternionArea
import Proofs.QuaternionDepth

/-! A quarter turn supplies a second direction from any nonzero
translation. Repeated commutation detects every lower central layer. -/
namespace Burau4.QuaternionCover
open NormalizedReflectionFrame Subgroup
open scoped commutatorElement

local notation "a" => FreeGroup.of false

def rotate (x : cover) : cover := ⟨a * x.val * a⁻¹, by
  change project _ = 1
  rw [map_mul,map_mul,map_inv,show project (x : F) = 1 from x.property]
  simp⟩

theorem vector_rotate (x : cover) : vector (rotate x) = quarterTurn (vector x) := by
  apply translation_injective
  rw [translation_vector]
  change atI (a * x.val * a⁻¹) = _
  rw [map_mul,map_mul,map_inv,← translation_vector x,rotate_translation]

theorem zero_of_rotate (x : cover) (h : wedges (vector x) (vector (rotate x)) = 0) : vector x = 1 := by
  have he := areas_zero h
  have hp := he 0 1
  have hq := he 2 3
  simp [vector_rotate,quarterTurn,area,coords] at hp hq
  apply Multiplicative.toAdd.injective
  change (vector x).toAdd = (0,0)
  ext <;> simp only [QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] <;>
    nlinarith [sq_nonneg (vector x).toAdd.1.re,sq_nonneg (vector x).toAdd.1.im,
      sq_nonneg (vector x).toAdd.2.re,sq_nonneg (vector x).toAdd.2.im]

theorem separated_rotate (x : cover) (h : vector x ≠ 1) : Separated x (rotate x) := by
  apply separated_of_vectors
  intro e
  apply h
  apply zero_of_rotate
  rw [← read_bracket,e,map_zero]

private theorem seed : vector (basis 1) ≠ 1 := by rw [vector_basis]; decide

theorem unbounded (n : ℕ) :
    ∃ x y : F, x ∈ Subgroup.derivedSeries F n ∧ y ∈ Subgroup.derivedSeries F n ∧ Separated x y := by
  have h := deeper_mem (basis 1) (rotate (basis 1)) n
  exact ⟨_,_,h.1,h.2,(separated_rotate _ seed).deeper_pair n⟩

private theorem layer (x y : cover) (N : Subgroup F) [N.Normal] (hx : (x : F) ∈ N)
    (h : bracket (direction (vector x)) (direction (vector y)) ≠ 0) (n : ℕ) :
    ∃ w : cover.lowerCentralSeries n, (w : F) ∈ N ∧ Skew (initial n w).toAdd ∧
      bracket (initial n w).toAdd (direction (vector y)) ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨x,hx,?_⟩
    rw [(initial_term 0 x).unique (first_term x)]
    exact ⟨skew_direction _,h⟩
  | succ n ih =>
    obtain ⟨w,hn,hw,hb⟩ := ih
    refine ⟨⟨⁅(w : F),(y : F)⁆,commutator_mem_commutator w.property y.property⟩,
      commutator_le_left N cover (commutator_mem_commutator hn y.property),?_⟩
    rw [initial_comm]
    exact ⟨hw.comm (skew_direction _),hw.repeat_right (skew_direction _) hb⟩

private theorem nested_mem (n : ℕ) : nested n ∈ cover := by
  change project _ = 1
  induction n with
  | zero => decide
  | succ n ih => rw [nested,map_commutatorElement,ih]; simp [commutatorElement_def]

/-- Even within arbitrarily deep terms of the lower central series
of F', every layer of the quaternion test detects new elements. -/
theorem sharp (m n : ℕ) : ∃ w : cover.lowerCentralSeries n,
    (w : F) ∈ (commutator F).lowerCentralSeries (m+1) ∧ initial n w ≠ 1 ∧
    (w : F) ∉ cover.lowerCentralSeries (n+1) ∧ rho (foldFree w) ≠ 1 := by
  let x : cover := ⟨nested (m+1),nested_mem _⟩
  have hn : vector x ≠ 1 := by
    intro he
    apply detected (m+1)
    change atI x = 1
    rw [← translation_vector x,he,map_one]
  have hb : bracket (direction (vector x)) (direction (vector (rotate x))) ≠ 0 := by
    intro e
    have hh := read_bracket (vector x) (vector (rotate x))
    rw [e,map_zero] at hh
    exact hn (zero_of_rotate _ hh.symm)
  obtain ⟨w,hw,_,h⟩ := layer x (rotate x) _ (depth (m+1)) hb n
  have hi : initial n w ≠ 1 := by
    intro he
    apply h
    simp [bracket,he]
  exact ⟨w,hw,hi,fun e => hi (initial_deeper w e),fun e => hi (initial_zero w e)⟩

end Burau4.QuaternionCover

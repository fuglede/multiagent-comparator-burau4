import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The four-strand reduced Burau representation

We use the Artin presentation of the braid group and the usual column-vector
matrices over the integer Laurent polynomial ring. The presentation and matrix
definitions are adapted from the companion `burau4lean` project's
`Burau4/Representation.lean`.
-/

namespace Burau4

/-- The three Artin generators, in strand order. -/
inductive Gen where
  | s1 | s2 | s3
  deriving DecidableEq

open Gen

/-- The two adjacent braid relations and the distant commutation relation. -/
def relators : Set (FreeGroup Gen) :=
  let a := FreeGroup.of s1
  let b := FreeGroup.of s2
  let c := FreeGroup.of s3
  {a * b * a * (b * a * b)⁻¹, b * c * b * (c * b * c)⁻¹, a * c * (c * a)⁻¹}

/-- The braid group on four strands. -/
abbrev Braid := PresentedGroup relators

/-- The Artin generator as an element of the presented group. -/
def sigma (g : Gen) : Braid := PresentedGroup.of g

/-- Extend a map on the Artin generators that respects the three relations. -/
def lift {G : Type*} [Group G] (f : Gen → G)
    (h12 : f s1 * f s2 * f s1 = f s2 * f s1 * f s2)
    (h23 : f s2 * f s3 * f s2 = f s3 * f s2 * f s3)
    (h13 : f s1 * f s3 = f s3 * f s1) : Braid →* G :=
  PresentedGroup.toGroup (f := f) (by
    intro r hr
    simp only [relators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> simp [h12, h23, h13])

@[simp] theorem lift_sigma {G : Type*} [Group G] (f : Gen → G) (h12 h23 h13) (g : Gen) :
    lift f h12 h23 h13 (sigma g) = f g :=
  PresentedGroup.toGroup.of _

theorem hom_ext {G : Type*} [Group G] {f h : Braid →* G}
    (hs : ∀ g, f (sigma g) = h (sigma g)) : f = h :=
  PresentedGroup.ext hs

private theorem of_relation {u v : FreeGroup Gen} (h : u * v⁻¹ ∈ relators) :
    PresentedGroup.mk relators u = PresentedGroup.mk relators v :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem h

theorem sigma121 : sigma s1 * sigma s2 * sigma s1 = sigma s2 * sigma s1 * sigma s2 := by
  let a := FreeGroup.of s1
  let b := FreeGroup.of s2
  simpa only [a, b, sigma, PresentedGroup.of, map_mul] using
    (of_relation (u := a * b * a) (v := b * a * b) (by simp [relators, a, b]))

theorem sigma232 : sigma s2 * sigma s3 * sigma s2 = sigma s3 * sigma s2 * sigma s3 := by
  let b := FreeGroup.of s2
  let c := FreeGroup.of s3
  simpa only [b, c, sigma, PresentedGroup.of, map_mul] using
    (of_relation (u := b * c * b) (v := c * b * c) (by simp [relators, b, c]))

theorem sigma13 : sigma s1 * sigma s3 = sigma s3 * sigma s1 := by
  let a := FreeGroup.of s1
  let c := FreeGroup.of s3
  simpa only [a, c, sigma, PresentedGroup.of, map_mul] using
    (of_relation (u := a * c) (v := c * a) (by simp [relators, a, c]))

abbrev R := LaurentPolynomial ℤ
abbrev M := Matrix (Fin 3) (Fin 3) R

/-- The Laurent indeterminate. -/
noncomputable def t : R := LaurentPolynomial.T 1

/-- The reduced Burau matrices in the basis of consecutive coordinate differences.
The unreduced column-vector block `!![1 - t, 1; t, 0]` preserves the coordinate sum.
Restricting to the sum-zero submodule gives these matrices. -/
noncomputable def genMatrix : Gen → M
  | s1 => !![-t, 1, 0; 0, 1, 0; 0, 0, 1]
  | s2 => !![1, 0, 0; t, -t, 1; 0, 0, 1]
  | s3 => !![1, 0, 0; 0, 1, 0; 0, t, -t]

@[simp] theorem genMatrix_det (g : Gen) : (genMatrix g).det = -t := by
  cases g <;> simp [genMatrix, Matrix.det_fin_three]

noncomputable def genUnit (g : Gen) : Mˣ :=
  Matrix.GeneralLinearGroup.mk'' (genMatrix g) (by
    rw [genMatrix_det]
    exact (LaurentPolynomial.isUnit_T (R := ℤ) 1).neg)

@[simp] theorem genUnit_val (g : Gen) : (genUnit g).val = genMatrix g := rfl

private theorem relation12 :
    genUnit s1 * genUnit s2 * genUnit s1 = genUnit s2 * genUnit s1 * genUnit s2 := by
  apply Units.ext
  simp [genMatrix]

private theorem relation23 :
    genUnit s2 * genUnit s3 * genUnit s2 = genUnit s3 * genUnit s2 * genUnit s3 := by
  apply Units.ext
  simp [genMatrix]

private theorem relation13 :
    genUnit s1 * genUnit s3 = genUnit s3 * genUnit s1 := by
  apply Units.ext
  simp [genMatrix]

/-- The integral reduced Burau representation of the four-strand braid group. -/
noncomputable def rho : Braid →* Mˣ := lift genUnit relation12 relation23 relation13

@[simp] theorem rho_sigma (g : Gen) : (rho (sigma g)).val = genMatrix g := by
  simp [rho]

/-- Faithfulness of the integral reduced Burau representation. -/
def Faithful : Prop := Function.Injective rho

end Burau4

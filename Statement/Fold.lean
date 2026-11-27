import Statement

/-! The three-strand Artin presentation, its split fold from four strands,
and the two folding-basis matrices used in the Burau reduction. -/

namespace Burau4

open Gen

/-- The three-strand Artin relation. The first generator is indexed by `false`. -/
def threeRelators : Set (FreeGroup Bool) :=
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  {a * b * a * (b * a * b)⁻¹}

/-- The three-strand braid group. -/
abbrev Braid3 := PresentedGroup threeRelators

/-- An Artin generator on three strands. -/
def sigmaThree (i : Bool) : Braid3 := PresentedGroup.of i

private theorem three_braid_relation :
    sigmaThree false * sigmaThree true * sigmaThree false =
      sigmaThree true * sigmaThree false * sigmaThree true := by
  let a := FreeGroup.of false
  let b := FreeGroup.of true
  simpa only [a, b, sigmaThree, PresentedGroup.of, map_mul] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := threeRelators)
      (x := a * b * a) (y := b * a * b) (by simp [threeRelators, a, b]))

/-- Identify the first and third generators in the three-strand Artin presentation. -/
def foldToThree : Braid →* Braid3 :=
  lift (fun g => sigmaThree (match g with | s1 | s3 => false | s2 => true))
    three_braid_relation three_braid_relation.symm rfl

/-- Include the first two Artin generators on four strands. -/
def threeSection : Braid3 →* Braid :=
  PresentedGroup.toGroup (f := fun i => if i then sigma s2 else sigma s1) (by
    intro r hr
    rw [threeRelators, Set.mem_singleton_iff] at hr
    subst r
    simp [sigma121])

@[simp] theorem threeSection_sigma (i : Bool) :
    threeSection (sigmaThree i) = if i then sigma s2 else sigma s1 :=
  PresentedGroup.toGroup.of _

@[simp] theorem foldToThree_sigma (g : Gen) :
    foldToThree (sigma g) = sigmaThree (match g with | s1 | s3 => false | s2 => true) :=
  lift_sigma _ _ _ _ _

/-- The image of each generator under the fold followed by the inclusion. -/
def foldGen : Gen → Braid
  | s1 | s3 => sigma s1
  | s2 => sigma s2

/-- Fold to the three-strand subgroup within the four-strand braid group. -/
def fold : Braid →* Braid := threeSection.comp foldToThree

@[simp] theorem fold_sigma (g : Gen) : fold (sigma g) = foldGen g := by
  cases g <;> simp [fold, foldGen]

/-- The first folding generator in the convention of Alperin–Farb–Noskov. -/
def foldA : Braid := sigma s3 * (sigma s1)⁻¹

/-- The conjugate of the first folding generator by the middle Artin generator. -/
def foldB : Braid := sigma s2 * foldA * (sigma s2)⁻¹

/-- Evaluate free words in the folding generators, with `false` denoting `foldA`. -/
def foldFree : FreeGroup Bool →* Braid :=
  FreeGroup.lift fun i => if i then foldB else foldA

@[simp] theorem foldFree_of_false : foldFree (FreeGroup.of false) = foldA := by simp [foldFree]

@[simp] theorem foldFree_of_true : foldFree (FreeGroup.of true) = foldB := by simp [foldFree]

/-- The Burau matrices of the two folding generators, in their `Bool` order. -/
noncomputable def foldMatrix (i : Bool) : M :=
  let u : R := LaurentPolynomial.T (-1)
  if i then !![0, -u ^ 2, u ^ 2; 0, -u, u - t; t, -1, 1 - t]
  else !![-u, u, 0; 0, 1, 0; 0, t, -t]

end Burau4

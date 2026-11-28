import Proofs.FoldKernel
import Mathlib.Tactic.FinCases

/-! Elementary changes of a free basis preserve the integral Burau kernel.
The shears come from braid conjugation. Reversing one basis generator also
uses the braid mirror and the Laurent involution. -/
namespace Burau4.Nielsen
open Gen

private abbrev F := FreeGroup Bool
private abbrev a : F := FreeGroup.of false
private abbrev b : F := FreeGroup.of true

/-- Reflect all three standard braid generators. -/
def mirror : Braid →* Braid := lift (fun i => (sigma i)⁻¹)
  (by simpa [mul_assoc] using congrArg Inv.inv sigma121)
  (by simpa [mul_assoc] using congrArg Inv.inv sigma232)
  (by simpa using congrArg Inv.inv sigma13.symm)

private theorem mirror_mirror (v : Braid) : mirror (mirror v) = v := by
  have h : mirror.comp mirror = MonoidHom.id _ := by
    apply hom_ext; intro i; simp [mirror]
  exact DFunLike.congr_fun h v

private noncomputable abbrev u : R := LaurentPolynomial.T (-1)
private theorem tu : t * u = 1 := by
  rw [t, ← LaurentPolynomial.T_add]; rfl
private noncomputable def diag (x : R) : M := !![1, 0, 0; 0, x, 0; 0, 0, x * x]
private noncomputable def diagonal : Mˣ :=
  ⟨diag t, diag u, by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [diag, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, tu, mul_mul_mul_comm t t u u], by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [diag, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two, tu, mul_mul_mul_comm u u t t]⟩

private noncomputable def involute : Mˣ →* Mˣ :=
  Units.map (LaurentPolynomial.invert (R := ℤ)).toRingHom.mapMatrix.toMonoidHom

private theorem generator_form (i : Gen) :
    rho (sigma i) * diagonal * involute (rho (sigma i)) = diagonal := by
  apply Units.ext
  change (rho (sigma i)).val * diag t *
    ((rho (sigma i)).val.map LaurentPolynomial.invert) = diag t
  rw [rho_sigma]
  have h : LaurentPolynomial.invert t = u := by simp [t]
  cases i <;> apply Matrix.ext <;> intro j k <;> fin_cases j <;> fin_cases k <;>
    simp [genMatrix, diag, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three,
      Matrix.cons_val_two, h, tu, mul_assoc]

/-- The mirror conjugates the entrywise Laurent involution by diag(1, t, t²). -/
private theorem mirror_formula (v : Braid) :
    rho (mirror v) = (MulAut.conj diagonal) (involute (rho v)) := by
  have h : rho.comp mirror = (MulAut.conj diagonal).toMonoidHom.comp (involute.comp rho) := by
    apply hom_ext; intro i
    change rho (mirror (sigma i)) = diagonal * involute (rho (sigma i)) * diagonal⁻¹
    simp only [mirror, lift_sigma, map_inv]
    apply mul_left_cancel (a := rho (sigma i))
    rw [mul_inv_cancel, ← mul_assoc, ← mul_assoc, generator_form, mul_inv_cancel]
  exact DFunLike.congr_fun h v

/-- The integral identity-matrix test is invariant under the braid mirror. -/
theorem mirror_ker (v : Braid) : rho (mirror v) = 1 ↔ rho v = 1 := by
  have forward (x : Braid) (h : rho x = 1) : rho (mirror x) = 1 := by simp [mirror_formula, h]
  exact ⟨fun h => mirror_mirror v ▸ forward _ h, forward v⟩

private def sub (x y : F) : F →* F := FreeGroup.lift fun i => if i then y else x
private abbrev PreservesKernel (f : F →* F) :=
  ∀ w, rho (foldFree (f w)) = 1 ↔ rho (foldFree w) = 1
private theorem comp_inv {f g : F →* F} (hf : PreservesKernel f) (hg : PreservesKernel g) :
    PreservesKernel (f.comp g) :=
  fun w => (hf (g w)).trans (hg w)
private theorem inner_inv (x : F) : PreservesKernel (MulAut.conj x).toMonoidHom := by
  intro w
  simp [MulAut.conj_apply, mul_inv_eq_one]

private def minus := sub a (a⁻¹ * b)
private def plus := sub a (a * b)
private def middle := sub b (b * a⁻¹ * b)
private def reflected := sub a⁻¹ (a⁻¹ * b * a⁻¹)
private def reverseA := sub a⁻¹ b
private def swap := sub b a

private theorem minus_inv : PreservesKernel minus := by
  have shear : foldFree.comp minus = (MulAut.conj (sigma s1)).toMonoidHom.comp foldFree := by
    apply FreeGroup.ext_hom
    intro i
    cases i <;> simp [minus, sub, a, b]
    · simpa [MulAut.conj_apply] using conj_s1_foldA.symm
    · simpa [MulAut.conj_apply] using conj_s1_foldB.symm
  intro w
  change rho ((foldFree.comp minus) w) = 1 ↔ _
  rw [shear]
  simp [MulAut.conj_apply, mul_inv_eq_one]

private theorem plus_inv : PreservesKernel plus := by
  have h : minus.comp plus = MonoidHom.id _ := by
    apply FreeGroup.ext_hom; intro i; cases i <;> simp [minus, plus, sub, a, b]
  intro w
  simpa only [← MonoidHom.comp_apply, h, MonoidHom.id_apply] using (minus_inv (plus w)).symm

private theorem middle_inv : PreservesKernel middle := by
  have h : foldFree.comp middle = (MulAut.conj (sigma s2)).toMonoidHom.comp foldFree := by
    apply FreeGroup.ext_hom; intro i; cases i <;> simp [middle, sub, a, b, foldFree]
    · rfl
    · exact conj_s2_foldB.symm
  intro w
  change rho ((foldFree.comp middle) w) = 1 ↔ _
  rw [h]
  simp [MulAut.conj_apply, mul_inv_eq_one]

private theorem reflected_inv : PreservesKernel reflected := by
  have ha : mirror foldA = foldA⁻¹ := by
    simpa [foldA, mirror] using (show Commute (sigma s3) (sigma s1) from sigma13.symm).inv_left.eq
  have hb : (sigma s2)⁻¹ * foldA⁻¹ * sigma s2 = foldA⁻¹ * foldB * foldA⁻¹ := by
    apply (MulAut.conj (sigma s2)).injective
    have h₁ : MulAut.conj (sigma s2) foldA = foldB := rfl
    calc
      (MulAut.conj (sigma s2)) ((sigma s2)⁻¹ * foldA⁻¹ * sigma s2) = foldA⁻¹ := by
        simp [MulAut.conj_apply, mul_assoc]
      _ = _ := by simp only [map_mul, map_inv, h₁, conj_s2_foldB]; group
  have h : foldFree.comp reflected = mirror.comp foldFree := by
    apply FreeGroup.ext_hom; intro i; cases i <;> simp [reflected, sub, a, b, foldFree, ha]
    rw [foldB, map_mul, map_mul, map_inv, ha]
    simpa only [mirror, lift_sigma, inv_inv, foldB] using hb.symm
  intro w
  change rho ((foldFree.comp reflected) w) = 1 ↔ _
  rw [h]
  exact mirror_ker _

private theorem reverse_inv : PreservesKernel reverseA := by
  have e : reverseA = (MulAut.conj a⁻¹).toMonoidHom.comp (plus.comp (plus.comp reflected)) := by
    apply FreeGroup.ext_hom; intro i; cases i <;> simp [reverseA, plus, reflected, sub, a, b]
    group
  rw [e]
  exact comp_inv (inner_inv _) (comp_inv plus_inv (comp_inv plus_inv reflected_inv))

private theorem swap_inv : PreservesKernel swap := by
  let k := (MulAut.conj a).toMonoidHom.comp (minus.comp minus)
  have e : swap = reverseA.comp (middle.comp k) := by
    apply FreeGroup.ext_hom; intro i; cases i <;>
      simp [swap, reverseA, middle, minus, sub, k, a, b]
    group
  rw [e]
  exact comp_inv reverse_inv
    (comp_inv middle_inv (comp_inv (inner_inv _) (comp_inv minus_inv minus_inv)))

/-- Elementary Nielsen moves, with both directions of a left shear. -/
inductive Move where
  | swapBasis | invertFirst | leftMultiplySecond | leftMultiplySecondInverse

/-- Extend the chosen basis change to the whole free group. -/
def Move.substitute : Move → FreeGroup Bool →* FreeGroup Bool
  | .swapBasis => swap
  | .invertFirst => reverseA
  | .leftMultiplySecond => plus
  | .leftMultiplySecondInverse => minus

/-- The images of the two free generators under one basis change. -/
def Move.image : Move → Bool → FreeGroup Bool
  | .swapBasis, i => FreeGroup.of (!i)
  | .invertFirst, false => (FreeGroup.of false)⁻¹
  | .leftMultiplySecond, true => FreeGroup.of false * FreeGroup.of true
  | .leftMultiplySecondInverse, true => (FreeGroup.of false)⁻¹ * FreeGroup.of true
  | _, i => FreeGroup.of i

@[simp] theorem Move.substitute_of (m : Move) (i : Bool) :
    m.substitute (FreeGroup.of i) = m.image i := by
  cases m <;> cases i <;> simp [Move.substitute, Move.image, swap, reverseA, plus, minus, sub, a, b]

/-- Apply consecutive elementary substitutions from left to right. -/
def reword (moves : List Move) (w : FreeGroup Bool) : FreeGroup Bool :=
  moves.foldl (fun v m => m.substitute v) w

/-- Every finite sequence of elementary Nielsen moves preserves the kernel
of the integral two-generator representation. -/
theorem reword_ker (moves : List Move) (w : FreeGroup Bool) :
    rho (foldFree (reword moves w)) = 1 ↔ rho (foldFree w) = 1 := by
  induction moves generalizing w with
  | nil => rfl
  | cons m l ih =>
    change rho (foldFree (reword l (m.substitute w))) = 1 ↔ _
    rw [ih]
    cases m
    · exact swap_inv w
    · exact reverse_inv w
    · exact plus_inv w
    · exact minus_inv w

end Burau4.Nielsen

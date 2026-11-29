import Proofs.FoldGenerators
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-! The constant Burau specialization at minus one and the first-order
specialization at plus one together detect the abelianization of the even
folding subgroup. -/
namespace Burau4.EvenFold

open scoped commutatorElement

/-- A finite generating family spans the abelianization by integer powers. -/
private theorem abelianization_eq_prod_zpow {ι K : Type*} [Fintype ι] [Group K]
    (g : ι → K) (hg : Subgroup.closure (Set.range g) = ⊤) (x : K) :
    ∃ n : ι → ℤ, Group.Abelianization.of x = ∏ i, Group.Abelianization.of (g i) ^ n i := by
  have hr : Subgroup.closure (Set.range (Group.Abelianization.of ∘ g)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hg,
      Subgroup.map_top_of_surjective _ (Group.Abelianization.surjective_of K)]
  apply Subgroup.exists_of_mem_closure_range (Group.Abelianization.of ∘ g) (Group.Abelianization.of x)
  rw [hr]
  exact Subgroup.mem_top _

/-- An abelian target detecting every exponent vector has commutator kernel. -/
private theorem ker_eq_commutator_of_zpow {ι K A : Type*} [Fintype ι] [Group K] [CommGroup A]
    (g : ι → K) (hg : Subgroup.closure (Set.range g) = ⊤) (f : K →* A)
    (detect : ∀ n : ι → ℤ, (∏ i, f (g i) ^ n i) = 1 → ∀ i, n i = 0) :
    f.ker = commutator K := by
  apply le_antisymm _ (Group.Abelianization.commutator_le_ker f)
  intro x hx
  obtain ⟨n, hn⟩ := abelianization_eq_prod_zpow g hg x
  have hmap : (∏ i, f (g i) ^ n i) = f x := by
    simpa using congrArg (Group.Abelianization.lift f) hn.symm
  have hz := detect n (hmap.trans (MonoidHom.mem_ker.mp hx))
  rw [← Group.Abelianization.ker_of K, MonoidHom.mem_ker]
  simpa [hz] using hn

local notation "F" => FreeGroup Bool
local notation "a" => FreeGroup.of false
local notation "b" => FreeGroup.of true

private abbrev Parity := Multiplicative (ZMod 2 × ZMod 2)

private def letterParity : Bool → Parity
  | false => Multiplicative.ofAdd (1, 0)
  | true => Multiplicative.ofAdd (0, 1)

private def parity : F →* Parity := FreeGroup.lift letterParity

/-- The words with even exponent sum in each folding generator. -/
def even : Subgroup F := parity.ker

private def representative (p : Parity) : F :=
  if p.toAdd.1 = 0 then
    if p.toAdd.2 = 0 then 1 else b
  else if p.toAdd.2 = 0 then a else a * b

private def gen : Fin 5 → F :=
  ![a * a, b * a * b⁻¹ * a⁻¹, b * b, a * b * a * b⁻¹, a * b * b * a⁻¹]

private abbrev H : Subgroup F := Subgroup.closure (Set.range gen)

private theorem gen_mem (i : Fin 5) : gen i ∈ H := Subgroup.subset_closure (Set.mem_range_self i)

private theorem schreier_step (p : Parity) (i : Bool) :
    representative p * FreeGroup.of i * (representative (p * parity (FreeGroup.of i)))⁻¹ ∈ H := by
  fin_cases p <;> cases i <;> simp only [parity, FreeGroup.lift_apply_of] <;>
    first
    | exact gen_mem 0
    | exact gen_mem 1
    | exact gen_mem 2
    | exact gen_mem 3
    | exact gen_mem 4
    | change a * a⁻¹ ∈ H; simp
    | change b * b⁻¹ ∈ H; simp
    | change (a * b) * (a * b)⁻¹ ∈ H; simp

private theorem schreier (w : F) (p : Parity) :
    representative p * w * (representative (p * parity w))⁻¹ ∈ H := by
  induction w using FreeGroup.induction_on generalizing p with
  | one => simp
  | of i => exact schreier_step p i
  | inv_of i ih =>
    rw [map_inv]
    have challenge := H.inv_mem (ih (p * (parity (FreeGroup.of i))⁻¹))
    simpa [mul_assoc] using challenge
  | mul w v hw hv =>
    rw [map_mul, ← mul_assoc p]
    have eq : representative p * (w * v) *
        (representative (p * parity w * parity v))⁻¹ =
        (representative p * w * (representative (p * parity w))⁻¹) *
        (representative (p * parity w) * v * (representative (p * parity w * parity v))⁻¹) := by
      group
    rw [eq]
    exact H.mul_mem (hw p) (hv (p * parity w))

private theorem representative_one : representative 1 = 1 := by
  have h : (1 : Parity).toAdd = (0, 0) := rfl
  simp [representative, h]

private theorem closure_eq_even : H = even := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    have ha : parity a = letterParity false := FreeGroup.lift_apply_of
    have hb : parity b = letterParity true := FreeGroup.lift_apply_of
    change parity (gen i) = 1
    fin_cases i <;> simp [gen, ha, hb] <;> decide
  · intro w hw
    have h : parity w = 1 := hw
    simpa [h, representative_one] using schreier w 1

/-- The even folding subgroup is killed by a map killing the first
generator and sending the second to a square-one element. -/
theorem even_le_ker_of_a_eq_one {G : Type*} [Group G] (f : F →* G)
    (ha : f a = 1) (hb : f b * f b = 1) : even ≤ f.ker := by
  rw [← closure_eq_even]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  change f (gen i) = 1
  fin_cases i <;> simp [gen, ha, hb]

private abbrev Exponents := Multiplicative (ℤ × ℤ)
private abbrev ZMatrix := Matrix (Fin 3) (Fin 3) ℤ
private abbrev D := DualNumber ℤ
private abbrev J := Matrix (Fin 3) (Fin 3) D
local instance : DecidableEq D := inferInstanceAs (DecidableEq (ℤ × ℤ))

private def exponents : F →* Exponents :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i then (0, 1) else (1, 0))

private def shift (p : Exponents) : ZMatrix :=
  let (m, n) := p.toAdd
  !![1 - n, -m - n, n; 0, 1, 0; -n, -m - n, 1 + n]

private def shiftHom : Exponents →* ZMatrix where
  toFun := shift
  map_one' := by decide
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shift, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private noncomputable def evalNegOne : R →+* ℤ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℤ) (-1 : ℤˣ)

/-- The folding representation evaluated at the unit minus one. -/
noncomputable def atNegOne : F →* ZMatrixˣ :=
  (Units.map (evalNegOne.mapMatrix (m := Fin 3)).toMonoidHom).comp (rho.comp foldFree)

private theorem atNegOne_eq : atNegOne = shiftHom.toHomUnits.comp exponents := by
  apply FreeGroup.ext_hom
  intro i
  apply Units.ext
  change ((rho (foldFree (FreeGroup.of i))).val.map evalNegOne) = shift (exponents (FreeGroup.of i))
  rw [rho_foldFree_of]
  have ht : evalNegOne t = -1 := by simp [evalNegOne, t, LaurentPolynomial.eval₂_T]
  have hu : evalNegOne (LaurentPolynomial.T (-1)) = -1 := by
    simp [evalNegOne, LaurentPolynomial.eval₂_T]
  have hu₂ : evalNegOne (LaurentPolynomial.T (-2)) = 1 := by
    rw [show (LaurentPolynomial.T (-2) : R) = LaurentPolynomial.T (-1) ^ 2 by
      rw [LaurentPolynomial.T_pow]; norm_num, map_pow, hu]
    norm_num
  cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [foldMatrix, ht, hu, hu₂, Matrix.map_apply, shift, exponents]

private theorem atNegOne_eq_one_iff (w : F) : atNegOne w = 1 ↔ exponents w = 1 := by
  rw [atNegOne_eq]
  constructor
  · intro h
    have hn := congrArg (fun x : ZMatrixˣ => x.val 0 2) h
    have hm := congrArg (fun x : ZMatrixˣ => x.val 0 1) h
    have hn' : (exponents w).toAdd.2 = 0 := by simpa [shiftHom, shift] using hn
    have hm' : -(exponents w).toAdd.1 - (exponents w).toAdd.2 = 0 := by
      simpa [shiftHom, shift] using hm
    apply Multiplicative.toAdd.injective
    apply Prod.ext
    · change _ = (0 : ℤ)
      omega
    · exact hn'
  · intro h
    simp [h]

private def dual (x y : ℤ) : D := (x, y)

@[simp] private theorem dual_fst (x y : ℤ) : (dual x y).fst = x := rfl
@[simp] private theorem dual_snd (x y : ℤ) : (dual x y).snd = y := rfl
@[simp] private theorem dual_mul (x u y v : ℤ) :
    dual x u * dual y v = dual (x * y) (x * v + u * y) := rfl
@[simp] private theorem dual_add (x u y v : ℤ) :
    dual x u + dual y v = dual (x + y) (u + v) := rfl

private def parameter : Dˣ :=
  ⟨dual 1 1, dual 1 (-1), by decide, by decide⟩

private noncomputable def evalPosJet : R →+* D :=
  LaurentPolynomial.eval₂ (Int.castRingHom D) parameter

/-- The folding representation to first order about one. -/
noncomputable def atPosOneJet : F →* Jˣ :=
  (Units.map (evalPosJet.mapMatrix (m := Fin 3)).toMonoidHom).comp (rho.comp foldFree)

private def genA : Jˣ :=
  ⟨!![dual (-1) 1, dual 1 (-1), 0; 0, 1, 0; 0, dual 1 1, dual (-1) (-1)],
   !![dual (-1) (-1), 1, 0; 0, 1, 0; 0, 1, dual (-1) 1],
   by decide, by decide⟩

private def genB : Jˣ :=
  ⟨!![0, dual (-1) 2, dual 1 (-2); 0, dual (-1) 1, dual 0 (-2); dual 1 1, -1, dual 0 (-1)],
   !![dual 0 (-1), dual (-1) 1, dual 1 (-1); dual 0 (-2), dual (-1) 1, 0; 1, dual (-1) 1, 0],
   by decide, by decide⟩

private theorem atPosOneJet_letter (i : Bool) :
    atPosOneJet (FreeGroup.of i) = (if i then genB else genA) := by
  apply Units.ext
  change ((rho (foldFree (FreeGroup.of i))).val.map evalPosJet) = _
  rw [rho_foldFree_of]
  have ht : evalPosJet t = dual 1 1 := by
    simp [evalPosJet, t, LaurentPolynomial.eval₂_T, parameter]
  have hu : evalPosJet (LaurentPolynomial.T (-1)) = dual 1 (-1) := by
    simp [evalPosJet, LaurentPolynomial.eval₂_T]
    rfl
  have hu₂ : evalPosJet (LaurentPolynomial.T (-2)) = dual 1 (-2) := by
    rw [show (LaurentPolynomial.T (-2) : R) = LaurentPolynomial.T (-1) ^ 2 by
      rw [LaurentPolynomial.T_pow]; norm_num, map_pow, hu]
    decide
  cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [foldMatrix, genA, genB, ht, hu, hu₂, Matrix.map_apply, dual] <;> decide

private def derivatives : Fin 5 → ZMatrix :=
  ![!![-2, 1, 0; 0, 0, 0; 0, -1, 2],
    !![0, -2, 0; -4, 2, 0; -2, 2, -2],
    !![-1, -1, 1; -2, 0, 2; -1, 1, 1],
    !![2, 1, 0; 4, -2, 0; 2, -1, 0],
    !![1, 1, -1; 2, 0, -2; 1, -1, -1]]

private def tangentMatrix (p : Multiplicative ZMatrix) : J :=
  fun i j => dual (if i = j then 1 else 0) (p.toAdd i j)

private def tangentHom : Multiplicative ZMatrix →* J where
  toFun := tangentMatrix
  map_one' := by decide
  map_mul' p q := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [tangentMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def tangent : Multiplicative ZMatrix →* Jˣ := tangentHom.toHomUnits

private theorem tangent_injective : Function.Injective tangent := by
  intro p q h
  apply Multiplicative.toAdd.injective
  ext i j
  exact congrArg (fun x : Jˣ => (x.val i j).snd) h

private theorem positive_gen (i : Fin 5) :
    atPosOneJet (gen i) = tangent (Multiplicative.ofAdd (derivatives i)) := by
  have ha : atPosOneJet a = genA := atPosOneJet_letter false
  have hb : atPosOneJet b = genB := atPosOneJet_letter true
  fin_cases i <;> simp [gen, map_mul, map_inv, ha, hb] <;> apply Units.ext <;> decide

private def evenGen (i : Fin 5) : even := ⟨gen i, closure_eq_even ▸ gen_mem i⟩

private theorem even_generates : Subgroup.closure (Set.range evenGen) = ⊤ := by
  apply Subgroup.map_injective even.subtype_injective
  rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype, ← Set.range_comp]
  exact closure_eq_even

private theorem even_positive_range : even ≤ tangent.range.comap atPosOneJet := by
  rw [← closure_eq_even]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨Multiplicative.ofAdd (derivatives i), (positive_gen i).symm⟩

private noncomputable def evenTangent : even →* Multiplicative ZMatrix :=
  (MonoidHom.ofInjective tangent_injective).symm.toMonoidHom.comp
    ((atPosOneJet.comp even.subtype).codRestrict tangent.range
      (fun w => even_positive_range w.property))

private theorem tangent_evenTangent (w : even) : tangent (evenTangent w) = atPosOneJet w := by
  exact congrArg Subtype.val ((MonoidHom.ofInjective tangent_injective).apply_symm_apply
    (⟨atPosOneJet w, even_positive_range w.property⟩ : tangent.range))

private theorem evenTangent_gen (i : Fin 5) :
    evenTangent (evenGen i) = Multiplicative.ofAdd (derivatives i) := by
  apply tangent_injective
  rw [tangent_evenTangent]
  exact positive_gen i

private def modTwo : Exponents →* Parity where
  toFun p := Multiplicative.ofAdd (↑p.toAdd.1, ↑p.toAdd.2)
  map_one' := by decide
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext (Int.cast_add ..) (Int.cast_add ..)

private theorem parity_eq : parity = modTwo.comp exponents := by
  apply FreeGroup.ext_hom
  intro i
  cases i <;> simp [parity, exponents, letterParity, modTwo]

private noncomputable def coordinates : even →* Multiplicative (Fin 5 → ℤ) where
  toFun w := Multiplicative.ofAdd
    ![(exponents w).toAdd.1, (exponents w).toAdd.2, (evenTangent w).toAdd 0 0,
      (evenTangent w).toAdd 0 1, (evenTangent w).toAdd 0 2]
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp
  map_mul' w v := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp only [Subgroup.coe_mul, map_mul] <;> rfl

private def columns : Fin 5 → Fin 5 → ℤ :=
  ![![2, 0, -2, 1, 0], ![0, 0, 0, -2, 0], ![0, 2, -1, -1, 1],
     ![2, 0, 2, 1, 0], ![0, 2, 1, 1, -1]]

private theorem coordinate_gen (j : Fin 5) :
    coordinates (evenGen j) = Multiplicative.ofAdd (columns j) := by
  have h := evenTangent_gen j
  simp only [coordinates, MonoidHom.coe_mk, OneHom.coe_mk, h]
  have ha : exponents a = Multiplicative.ofAdd (1, 0) := FreeGroup.lift_apply_of
  have hb : exponents b = Multiplicative.ofAdd (0, 1) := FreeGroup.lift_apply_of
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases j <;> fin_cases i <;> simp [evenGen, gen, ha, hb, columns, derivatives]

private theorem zero_multiplicities {n : Fin 5 → ℤ}
    (h : (∏ j, coordinates (evenGen j) ^ n j) = 1) : n = 0 := by
  have value (i : Fin 5) : ∑ j, n j * columns j i = 0 := by
    have e := congrArg (fun p : Multiplicative (Fin 5 → ℤ) => p.toAdd i) h
    simpa [Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, coordinate_gen] using e
  have h₀ := value 0
  have h₁ := value 1
  have h₂ := value 2
  have h₃ := value 3
  have h₄ := value 4
  norm_num [Fin.sum_univ_five, columns] at h₀ h₁ h₂ h₃ h₄
  have e₀ : n 0 = 0 := by omega
  have e₁ : n 1 = 0 := by omega
  have e₂ : n 2 = 0 := by omega
  have e₃ : n 3 = 0 := by omega
  have e₄ : n 4 = 0 := by omega
  funext i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂
  · exact e₃
  · exact e₄

private theorem coordinate_kernel : coordinates.ker = commutator even :=
  ker_eq_commutator_of_zpow evenGen even_generates coordinates fun _ h =>
    by rw [zero_multiplicities h]; intro i; rfl

/-- The joint identity test at minus one and to first order at plus one
detects exactly the abelianized quotient of the even-word subgroup. -/
theorem joint_kernel_eq : atNegOne.ker ⊓ atPosOneJet.ker = ⁅even, even⁆ := by
  apply le_antisymm
  · intro w hw
    have hex : exponents w = 1 := (atNegOne_eq_one_iff w).mp hw.1
    have hpos : atPosOneJet w = 1 := hw.2
    have hEven : w ∈ even := by
      change parity w = 1
      simp [parity_eq, hex]
    let x : even := ⟨w, hEven⟩
    have htan : evenTangent x = 1 := by
      apply tangent_injective
      rw [tangent_evenTangent, map_one]
      exact hpos
    have hcoords : coordinates x = 1 := by
      apply Multiplicative.toAdd.injective
      funext i
      have hex' : exponents x = 1 := hex
      fin_cases i <;> simp [coordinates, hex', htan]
    have hx : x ∈ commutator even := coordinate_kernel ▸ hcoords
    rw [← Subgroup.map_subtype_commutator]
    exact ⟨x, hx, rfl⟩
  · apply (Subgroup.commutator_le).mpr
    intro u hu v hv
    have hu' : atPosOneJet u = tangent (evenTangent (⟨u, hu⟩ : even)) :=
      (tangent_evenTangent ⟨u, hu⟩).symm
    have hv' : atPosOneJet v = tangent (evenTangent (⟨v, hv⟩ : even)) :=
      (tangent_evenTangent ⟨v, hv⟩).symm
    constructor
    · change atNegOne ⁅u,v⁆ = 1
      apply (atNegOne_eq_one_iff _).mpr
      rw [map_commutatorElement]
      exact (Commute.all _ _).commutator_eq
    · change atPosOneJet ⁅u,v⁆ = 1
      rw [map_commutatorElement, hu', hv', ← map_commutatorElement,
        (Commute.all _ _).commutator_eq, map_one]

/-- Every integral folding kernel word lies in the commutator subgroup of
the parity cover. -/
theorem mem_commutator_even_of_rho_eq_one {w : F} (h : rho (foldFree w) = 1) :
    w ∈ ⁅even, even⁆ := by
  rw [← joint_kernel_eq]
  exact ⟨by simp [atNegOne, h], by simp [atPosOneJet, h]⟩

end Burau4.EvenFold

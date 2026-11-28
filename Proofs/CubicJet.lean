import Proofs.SecondJetSharp

/-! The cubic evaluation and correction lattice for the folding group. -/
namespace Burau4.CubicJet

open scoped commutatorElement
open FirstJet (F a b c layer)
open SecondJet (Cubic P Coeff cubic cubicA cubicB cubicJet_gen wordThree wordFour wordFive wordSix)

noncomputable abbrev jet := SecondJet.cubicJet

abbrev Coord := Multiplicative (ℤ × ℤ × ℤ)

def coord (x y z : ℤ) : Coord := Multiplicative.ofAdd (x, y, z)

local instance : DecidableEq (DualNumber ℤ) := inferInstanceAs (DecidableEq (ℤ × ℤ))
local instance : DecidableEq Coeff := inferInstanceAs (DecidableEq (DualNumber ℤ × DualNumber ℤ))
local instance : DecidableEq Cubic := inferInstanceAs (DecidableEq (Coeff × Coeff))

private def pure (p r : ℤ) : Cubic := cubic p 0 0 r

private theorem pure_add (p r q s : ℤ) :
    pure p r + pure q s = pure (p + q) (r + s) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  all_goals first | rfl | change 6*r+6*s = 6*(r+s); ring

private theorem pure_mul (p r q s : ℤ) :
    pure p r * pure q s = pure (p*q) (p*s+r*q) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · rfl
  · change p*0 + 0*q = 0
    ring
  · change p*0 + 0*q = 0
    ring
  · change (p*0+0*0)+(0*0+0*q) = 0
    ring
  · change p*0 + 0*q = 0
    ring
  · change (p*0+0*0)+(0*0+0*q) = 0
    ring
  · change (p*0+0*0)+(0*0+0*q) = 0
    ring
  · change ((p*(6*s)+0*0)+(0*0+0*0))+((0*0+0*0)+(0*0+(6*r)*q)) = 6*(p*s+r*q)
    ring

-- The mixed coefficient is six times the ordinary Taylor coefficient.
-- The ambient coordinates below are scaled by six relative to the correction basis.
private def tangentMatrix (p : Coord) : P :=
  let (x, y, z) := p.toAdd
  !![pure 1 (20*y-6*z), pure 0 (-6*x+18*y-6*z), pure 0 (-12*y+6*z);
     0, pure 1 (-4*y), 0;
     pure 0 (24*y-6*z), pure 0 (-6*x+18*y-6*z), pure 1 (-16*y+6*z)]

private def tangentHom : Coord →* P where
  toFun := tangentMatrix
  map_one' := by decide
  map_mul' p q := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [tangentMatrix, Matrix.mul_apply, Fin.sum_univ_three, pure_add, pure_mul,
        show (0 : Cubic) = pure 0 0 by rfl] <;>
      congr 1 <;> ring

def tangent : Coord →* Pˣ := tangentHom.toHomUnits

theorem tangent_injective : Function.Injective tangent := by
  intro p q h
  have h₁ := congrArg (fun P : Pˣ => (P.val 1 1).snd.snd.snd) h
  have h₂ := congrArg (fun P : Pˣ => (P.val 0 2).snd.snd.snd) h
  have h₃ := congrArg (fun P : Pˣ => (P.val 0 1).snd.snd.snd) h
  change 6*(-4*p.toAdd.2.1) = 6*(-4*q.toAdd.2.1) at h₁
  change 6*(-12*p.toAdd.2.1+6*p.toAdd.2.2) = 6*(-12*q.toAdd.2.1+6*q.toAdd.2.2) at h₂
  change 6*(-6*p.toAdd.1+18*p.toAdd.2.1-6*p.toAdd.2.2) =
    6*(-6*q.toAdd.1+18*q.toAdd.2.1-6*q.toAdd.2.2) at h₃
  apply Multiplicative.toAdd.injective
  ext <;> omega

private def scaleSix : Coord →* Coord where
  toFun p := coord (6*p.toAdd.1) (6*p.toAdd.2.1) (6*p.toAdd.2.2)
  map_one' := rfl
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [coord] <;> ring

/-- The cubic corrections represented by the three chosen weight-six words. -/
def correction : Coord →* Pˣ := tangent.comp scaleSix

theorem tangent_mem_correction_range (p : Coord) :
    tangent p ∈ correction.range ↔ 6 ∣ p.toAdd.1 ∧ 6 ∣ p.toAdd.2.1 ∧ 6 ∣ p.toAdd.2.2 := by
  constructor
  · rintro ⟨q, hq⟩
    have hq' := tangent_injective (show tangent (scaleSix q) = tangent p from hq)
    rw [← hq']
    exact ⟨⟨q.toAdd.1, rfl⟩, ⟨q.toAdd.2.1, rfl⟩, ⟨q.toAdd.2.2, rfl⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    use coord x y z
    change tangent (coord (6*x) (6*y) (6*z)) = tangent p
    congr 1
    apply Multiplicative.toAdd.injective
    exact Prod.ext hx.symm (Prod.ext hy.symm hz.symm)

set_option maxHeartbeats 2500000

-- Exact Taylor matrices of the commutator prefixes used below.
-- The finite decisions check the tables against the generator matrices.
private def twoMatrix : Pˣ :=
  ⟨!![cubic 1 4 16 29, cubic 0 6 21 50, 0;
     cubic 0 0 (-6) (-3), cubic 1 (-2) (-5) (-9), 0;
     cubic 0 6 (-3) 2, cubic 0 6 3 5, cubic 1 (-2) 1 0],
    !![cubic 1 (-4) 0 (-1), cubic 0 (-6) (-9) (-14), 0;
     cubic 0 0 6 (-9), cubic 1 2 9 1, 0;
     cubic 0 (-6) 15 (-14), cubic 0 (-6) 9 (-5), cubic 1 2 3 4], by decide, by decide⟩

private def threeMatrix : Bool → Pˣ
  | false =>
    ⟨!![cubic 1 0 (-6) (-15), cubic 0 (-6) (-51) (-197), 0;
     cubic 0 0 0 (-6), cubic 1 0 6 15, 0;
     cubic 0 0 6 (-63), cubic 0 (-6) (-9) (-158), 1],
    !![cubic 1 0 6 15, cubic 0 6 51 197, 0;
     cubic 0 0 0 6, cubic 1 0 (-6) (-15), 0;
     cubic 0 0 (-6) 63, cubic 0 6 9 86, 1], by decide, by decide⟩
  | true =>
    ⟨!![cubic 1 (-6) (-33) 34, cubic 0 (-6) (-39) (-5), cubic 0 6 33 38;
     cubic 0 0 30 (-51), cubic 1 0 30 (-21), cubic 0 0 (-18) 9;
     cubic 0 (-6) 9 43, cubic 0 (-6) 3 46, cubic 1 6 3 (-13)],
    !![cubic 1 6 33 38, cubic 0 6 39 77, cubic 0 (-6) (-33) (-110);
     cubic 0 0 (-30) (-21), cubic 1 0 (-30) (-51), cubic 0 0 18 63;
     cubic 0 6 (-9) (-43), cubic 0 6 (-3) (-46), cubic 1 (-6) (-3) 13], by decide, by decide⟩

private def fourMatrix : Bool → Bool → Pˣ
  | false, false =>
    ⟨!![cubic 1 0 0 (-6), cubic 0 0 18 93, 0;
     0, cubic 1 0 0 6, 0;
     cubic 0 0 0 6, cubic 0 0 (-6) 63, 1],
    !![cubic 1 0 0 6, cubic 0 0 (-18) (-93), 0;
     0, cubic 1 0 0 (-6), 0;
     cubic 0 0 0 (-6), cubic 0 0 6 (-63), 1], by decide, by decide⟩
  | false, true =>
    ⟨!![cubic 1 0 (-6) 129, cubic 0 0 (-24) 96, cubic 0 0 6 (-39);
     cubic 0 0 0 (-6), cubic 1 0 (-12) (-30), cubic 0 0 0 (-18);
     cubic 0 0 (-18) 129, cubic 0 0 (-48) 96, cubic 1 0 18 (-99)],
    !![cubic 1 0 6 (-129), cubic 0 0 24 (-96), cubic 0 0 (-6) 39;
     cubic 0 0 0 6, cubic 1 0 12 30, cubic 0 0 0 18;
     cubic 0 0 18 (-129), cubic 0 0 48 (-96), cubic 1 0 (-18) 99], by decide, by decide⟩
  | true, false =>
    ⟨!![cubic 1 0 30 (-51), cubic 0 0 48 (-48), cubic 0 0 (-30) (-111);
     cubic 0 0 0 30, cubic 1 0 (-12) 42, cubic 0 0 0 18;
     cubic 0 0 18 (-87), cubic 0 0 24 (-120), cubic 1 0 (-18) 9],
    !![cubic 1 0 (-30) 51, cubic 0 0 (-48) 48, cubic 0 0 30 111;
     cubic 0 0 0 (-30), cubic 1 0 12 (-42), cubic 0 0 0 (-18);
     cubic 0 0 (-18) 87, cubic 0 0 (-24) 120, cubic 1 0 18 (-9)], by decide, by decide⟩
  | true, true =>
    ⟨!![cubic 1 0 6 (-33), cubic 0 0 6 (-27), cubic 0 0 (-6) 33;
     cubic 0 0 (-24) (-6), cubic 1 0 (-24) (-30), cubic 0 0 24 18;
     cubic 0 0 (-18) (-51), cubic 0 0 (-18) (-69), cubic 1 0 18 63],
    !![cubic 1 0 (-6) 33, cubic 0 0 (-6) 27, cubic 0 0 6 (-33);
     cubic 0 0 24 6, cubic 1 0 24 30, cubic 0 0 (-24) (-18);
     cubic 0 0 18 51, cubic 0 0 18 69, cubic 1 0 (-18) (-63)], by decide, by decide⟩

private def fiveMatrix : Bool → Bool → Bool → Pˣ
  | false, false, false =>
    ⟨!![1, cubic 0 0 0 (-6), 0;
     0, 1, 0;
     0, cubic 0 0 0 (-6), 1],
    !![1, cubic 0 0 0 6, 0;
     0, 1, 0;
     0, cubic 0 0 0 6, 1], by decide, by decide⟩
  | false, false, true =>
    ⟨!![cubic 1 0 0 (-6), cubic 0 0 24 48, cubic 0 0 0 6;
     0, cubic 1 0 0 (-12), 0;
     cubic 0 0 0 30, cubic 0 0 24 24, cubic 1 0 0 18],
    !![cubic 1 0 0 6, cubic 0 0 (-24) (-48), cubic 0 0 0 (-6);
     0, cubic 1 0 0 12, 0;
     cubic 0 0 0 (-30), cubic 0 0 (-24) (-24), cubic 1 0 0 (-18)], by decide, by decide⟩
  | false, true, false =>
    ⟨!![cubic 1 0 0 (-6), cubic 0 0 (-12) (-132), cubic 0 0 0 (-30);
     0, cubic 1 0 0 24, 0;
     cubic 0 0 0 (-42), cubic 0 0 (-12) (-120), cubic 1 0 0 (-18)],
    !![cubic 1 0 0 6, cubic 0 0 12 132, cubic 0 0 0 30;
     0, cubic 1 0 0 (-24), 0;
     cubic 0 0 0 42, cubic 0 0 12 120, cubic 1 0 0 18], by decide, by decide⟩
  | false, true, true =>
    ⟨!![cubic 1 0 12 30, cubic 0 0 12 24, cubic 0 0 (-12) 42;
     cubic 0 0 0 12, cubic 1 0 0 (-48), cubic 0 0 0 12;
     cubic 0 0 12 78, cubic 0 0 12 12, cubic 1 0 (-12) 18],
    !![cubic 1 0 (-12) (-30), cubic 0 0 (-12) (-24), cubic 0 0 12 (-42);
     cubic 0 0 0 (-12), cubic 1 0 0 48, cubic 0 0 0 (-12);
     cubic 0 0 (-12) (-78), cubic 0 0 (-12) (-12), cubic 1 0 12 (-18)], by decide, by decide⟩
  | true, false, false =>
    ⟨!![cubic 1 0 0 30, cubic 0 0 (-12) 192, cubic 0 0 0 78;
     0, cubic 1 0 0 (-48), 0;
     cubic 0 0 0 66, cubic 0 0 (-12) 204, cubic 1 0 0 18],
    !![cubic 1 0 0 (-30), cubic 0 0 12 (-192), cubic 0 0 0 (-78);
     0, cubic 1 0 0 48, 0;
     cubic 0 0 0 (-66), cubic 0 0 12 (-204), cubic 1 0 0 (-18)], by decide, by decide⟩
  | true, false, true =>
    ⟨!![cubic 1 0 12 102, cubic 0 0 12 132, cubic 0 0 (-12) (-174);
     cubic 0 0 0 12, cubic 1 0 0 24, cubic 0 0 0 12;
     cubic 0 0 12 78, cubic 0 0 12 120, cubic 1 0 (-12) (-126)],
    !![cubic 1 0 (-12) (-102), cubic 0 0 (-12) (-132), cubic 0 0 12 174;
     cubic 0 0 0 (-12), cubic 1 0 0 (-24), cubic 0 0 0 (-12);
     cubic 0 0 (-12) (-78), cubic 0 0 (-12) (-120), cubic 1 0 12 126], by decide, by decide⟩
  | true, true, false =>
    ⟨!![cubic 1 0 (-24) (-6), cubic 0 0 (-24) (-48), cubic 0 0 24 78;
     cubic 0 0 0 (-24), cubic 1 0 0 (-12), cubic 0 0 0 (-24);
     cubic 0 0 (-24) 6, cubic 0 0 (-24) (-24), cubic 1 0 24 18],
    !![cubic 1 0 24 6, cubic 0 0 24 48, cubic 0 0 (-24) (-78);
     cubic 0 0 0 24, cubic 1 0 0 12, cubic 0 0 0 24;
     cubic 0 0 24 (-6), cubic 0 0 24 24, cubic 1 0 (-24) (-18)], by decide, by decide⟩
  | true, true, true =>
    ⟨!![cubic 1 0 0 (-6), cubic 0 0 0 (-6), cubic 0 0 0 6;
     0, 1, 0;
     cubic 0 0 0 (-6), cubic 0 0 0 (-6), cubic 1 0 0 6],
    !![cubic 1 0 0 6, cubic 0 0 0 6, cubic 0 0 0 (-6);
     0, 1, 0;
     cubic 0 0 0 6, cubic 0 0 0 6, cubic 1 0 0 (-6)], by decide, by decide⟩

private def sixthCoords : Bool → Bool → Bool → Bool → Coord
  | false, false, false, false => coord 0 0 0
  | false, false, false, true => coord 0 0 0
  | false, false, true, false => coord 1 0 0
  | false, false, true, true => coord 0 (-2) (-3)
  | false, true, false, false => coord (-2) 0 0
  | false, true, false, true => coord 0 1 0
  | false, true, true, false => coord 3 1 3
  | false, true, true, true => coord 0 0 4
  | true, false, false, false => coord 4 0 0
  | true, false, false, true => coord 0 1 6
  | true, false, true, false => coord (-3) 1 3
  | true, false, true, true => coord 0 0 (-2)
  | true, true, false, false => coord 3 (-2) (-6)
  | true, true, false, true => coord 0 0 1
  | true, true, true, false => coord 0 0 0
  | true, true, true, true => coord 0 0 0

private theorem jet_two : jet c = twoMatrix := by
  change jet ⁅FreeGroup.of false, FreeGroup.of true⁆ = _
  rw [map_commutatorElement, cubicJet_gen, cubicJet_gen]
  apply Units.ext
  decide

private theorem jet_three (x : Bool) : jet (wordThree x) = threeMatrix x := by
  have h : wordThree x = ⁅c, FreeGroup.of x⁆ := by cases x <;> rfl
  rw [h, map_commutatorElement, jet_two, cubicJet_gen]
  cases x <;> apply Units.ext <;> decide

private theorem jet_four (x y : Bool) : jet (wordFour (x,y)) = fourMatrix x y := by
  change jet ⁅wordThree x, FreeGroup.of y⁆ = _
  rw [map_commutatorElement, jet_three, cubicJet_gen]
  cases x <;> cases y <;> apply Units.ext <;> decide

private theorem jet_five (x y z : Bool) : jet (wordFive ((x,y),z)) = fiveMatrix x y z := by
  change jet ⁅wordFour (x,y), FreeGroup.of z⁆ = _
  rw [map_commutatorElement, jet_four, cubicJet_gen]
  cases x <;> cases y <;> cases z <;> apply Units.ext <;> decide

private theorem jet_six (w x y z : Bool) :
    jet (wordSix (((w,x),y),z)) = correction (sixthCoords w x y z) := by
  change jet ⁅wordFive ((w,x),y), FreeGroup.of z⁆ = _
  rw [map_commutatorElement, jet_five, cubicJet_gen]
  cases w <;> cases x <;> cases y <;> cases z <;> apply Units.ext <;> decide

/-- The four quadratic-blind degree-five representatives in the proposal's order. -/
def blindWord : Fin 4 → F :=
  ![wordFive ((false,false),false),
    wordFive ((false,true),false)^2 * wordFive ((false,false),true),
    wordFive ((true,true),false) * wordFive ((false,true),true)^2,
    wordFive ((true,true),true)]

def blindCoord : Fin 4 → Coord := ![coord 1 0 0, coord 36 (-9) (-27), coord 0 27 81, coord 0 0 1]

theorem blindWord_image (i : Fin 4) : jet (blindWord i) = tangent (blindCoord i) := by
  fin_cases i
  · change jet (wordFive ((false,false),false)) = _
    rw [jet_five]
    apply Units.ext
    decide
  · change jet (wordFive ((false,true),false)^2 * wordFive ((false,false),true)) = _
    rw [map_mul, map_pow, jet_five, jet_five]
    apply Units.ext
    decide
  · change jet (wordFive ((true,true),false) * wordFive ((false,true),true)^2) = _
    rw [map_mul, map_pow, jet_five, jet_five]
    apply Units.ext
    decide
  · change jet (wordFive ((true,true),true)) = _
    rw [jet_five]
    apply Units.ext
    decide

private def axis : Fin 3 → Coord := ![coord 1 0 0, coord 0 1 0, coord 0 0 1]

private theorem axes (p : Coord) :
    axis 0 ^ p.toAdd.1 * axis 1 ^ p.toAdd.2.1 * axis 2 ^ p.toAdd.2.2 = p := by
  apply Multiplicative.toAdd.injective
  ext <;> simp [axis, coord]

private def signedGen (i inv : Bool) : Pˣ :=
  let g := if i then cubicB else cubicA
  if inv then g⁻¹ else g

private def twist (i inv : Bool) (p : Coord) : Coord :=
  let (x, y, z) := p.toAdd
  let delta := (if inv then 2 else -2) * y
  if i then coord x y (z + delta) else coord (x + delta) y z

private theorem conjugate_axis (i inv : Bool) (k : Fin 3) :
    signedGen i inv * correction (axis k) * (signedGen i inv)⁻¹ =
      correction (twist i inv (axis k)) := by
  cases i <;> cases inv <;> fin_cases k <;> apply Units.ext <;> decide

private theorem conjugate_in_range (i inv : Bool) (p : Coord) :
    signedGen i inv * correction p * (signedGen i inv)⁻¹ ∈ correction.range := by
  let conj := (MulAut.conj (signedGen i inv)).toMonoidHom
  have base (k : Fin 3) : conj (correction (axis k)) ∈ correction.range :=
    ⟨twist i inv (axis k), (conjugate_axis i inv k).symm⟩
  change conj (correction p) ∈ correction.range
  rw [← axes p]
  simp only [map_mul, map_zpow]
  exact correction.range.mul_mem
    (correction.range.mul_mem (correction.range.zpow_mem (base 0) _)
      (correction.range.zpow_mem (base 1) _))
    (correction.range.zpow_mem (base 2) _)

private theorem normalizer_gen (i : Bool) :
    jet (FreeGroup.of i) ∈ Subgroup.normalizer (correction.range : Set Pˣ) := by
  rw [cubicJet_gen]
  apply Subgroup.mem_normalizer_iff.mpr
  intro q
  constructor
  · rintro ⟨p, rfl⟩
    exact conjugate_in_range i false p
  · rintro ⟨p, hp⟩
    have h := conjugate_in_range i true p
    change (if i then cubicB else cubicA)⁻¹ * correction p *
      ((if i then cubicB else cubicA)⁻¹)⁻¹ ∈ correction.range at h
    rw [hp] at h
    have e : (if i then cubicB else cubicA)⁻¹ *
        ((if i then cubicB else cubicA) * q * (if i then cubicB else cubicA)⁻¹) *
        ((if i then cubicB else cubicA)⁻¹)⁻¹ = q := by group
    simpa only [e] using h

private theorem normalizer_all (w : F) :
    jet w ∈ Subgroup.normalizer (correction.range : Set Pˣ) := by
  have h : Subgroup.closure (Set.range (FreeGroup.of : Bool → F)) ≤
      (Subgroup.normalizer (correction.range : Set Pˣ)).comap jet := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    exact normalizer_gen i
  rw [FreeGroup.closure_range_of Bool] at h
  exact h (Subgroup.mem_top w)

private instance : (correction.range.comap jet).Normal where
  conj_mem x hx g := by
    change jet (g * x * g⁻¹) ∈ correction.range
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.mem_normalizer_iff.mp (normalizer_all g) (jet x)).mp hx

private theorem sixth_upper : layer 5 ≤ correction.range.comap jet := by
  rw [SecondJet.generate_six]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨⟨⟨⟨w,x⟩,y⟩,z⟩, rfl⟩
  exact ⟨sixthCoords w x y z, (jet_six w x y z).symm⟩

/-- The weight-six words giving the correction basis. -/
def correctionBasis : Fin 3 → F :=
  ![wordSix (((false,false),true),false),
    wordSix (((false,true),false),true),
    wordSix (((true,true),false),true)]

theorem correctionBasis_mem (i : Fin 3) : correctionBasis i ∈ layer 5 := by
  rw [SecondJet.generate_six]
  fin_cases i <;> apply Subgroup.subset_normalClosure <;> exact ⟨_, rfl⟩

private theorem correctionBasis_image (i : Fin 3) : jet (correctionBasis i) = correction (axis i) := by
  fin_cases i
  · exact jet_six false false true false
  · exact jet_six false true false true
  · exact jet_six true true false true

/-- The cubic image of γ₆ is exactly the three-dimensional correction lattice. -/
theorem sixth_image : (layer 5).map jet = correction.range := by
  apply le_antisymm (Subgroup.map_le_iff_le_comap.mpr sixth_upper)
  rintro _ ⟨p, rfl⟩
  have base (i : Fin 3) : correction (axis i) ∈ (layer 5).map jet :=
    ⟨correctionBasis i, correctionBasis_mem i, correctionBasis_image i⟩
  rw [← axes p]
  simp only [map_mul, map_zpow]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ (base 0) _)
    (Subgroup.zpow_mem _ (base 1) _)) (Subgroup.zpow_mem _ (base 2) _)

private abbrev forget : Cubic →+* Coeff := (TrivSqZeroExt.fstHom ℤ _ _).toRingHom

private theorem forget_eval (x : R) : forget (SecondJet.evalCubic x) = SecondJet.eval x := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n z =>
    have h : Units.map forget.toMonoidHom SecondJet.cubicParameter = SecondJet.parameter := by
      apply Units.ext
      rfl
    have hp := congrArg (fun u : Coeffˣ => u.val)
      ((Units.map forget.toMonoidHom).map_zpow SecondJet.cubicParameter n)
    rw [h] at hp
    simp only [SecondJet.evalCubic, SecondJet.eval, map_mul, LaurentPolynomial.eval₂_C,
      LaurentPolynomial.eval₂_T, map_intCast, Int.coe_castRingHom]
    exact congrArg (fun r : Coeff => (z : Coeff) * r) hp

theorem quadratic_of_cubic_identity {w : F} (h : jet w = 1) : SecondJet.jet w = 1 := by
  have hm := congrArg (fun u : Pˣ => u.val.map forget) h
  apply Units.ext
  apply Matrix.ext; intro i j
  have entry := congrFun (congrFun hm i) j
  change forget (SecondJet.evalCubic ((rho (foldFree w)).val i j)) = (Matrix.map (1 : P) forget) i j at entry
  rw [forget_eval, Matrix.map_one _ (by simp) (by simp)] at entry
  exact entry

/-- The cubic coefficient of the four blind generators admits a sixth-layer
correction precisely for the stated congruence classes. -/
theorem congruences (k₁ k₂ k₃ k₄ : ℤ) :
    tangent (coord (k₁+36*k₂) (-9*k₂+27*k₃) (-27*k₂+81*k₃+k₄)) ∈ correction.range ↔
      6 ∣ k₁ ∧ 6 ∣ k₄ ∧ 2 ∣ (k₂-k₃) := by
  rw [tangent_mem_correction_range]
  change (6 ∣ k₁+36*k₂) ∧ (6 ∣ -9*k₂+27*k₃) ∧ (6 ∣ -27*k₂+81*k₃+k₄) ↔ _
  omega

theorem integral_in_cubic_kernel {w : F} (h : rho (foldFree w) = 1) : jet w = 1 := by
  simp [jet, SecondJet.cubicJet, h]

/-- A cubic-kernel lift of six times the first quadratic-blind class. -/
def witness : F := blindWord 0 ^ (6 : ℕ) * (correctionBasis 0)⁻¹

theorem witness_image : jet witness = 1 := by
  rw [witness, map_mul, map_pow, map_inv, blindWord_image, correctionBasis_image,
    ← map_pow]
  have h : blindCoord 0 ^ (6 : ℕ) = scaleSix (axis 0) := by decide
  rw [h]
  change correction (axis 0) * (correction (axis 0))⁻¹ = 1
  exact mul_inv_cancel _

section ModFive

-- Evaluation at the unit 2 in Z/5Z separates the witness from the integral kernel.
private abbrev K := ZMod 5
private abbrev Q := Matrix (Fin 3) (Fin 3) K

private def parameterFive : Kˣ := ⟨2, 3, by decide, by decide⟩

private noncomputable def evalFive : R →+* K :=
  LaurentPolynomial.eval₂ (Int.castRingHom K) parameterFive

private noncomputable def modFive : F →* Qˣ :=
  (Units.map (evalFive.mapMatrix (m := Fin 3)).toMonoidHom).comp (rho.comp foldFree)

private def evalA : Qˣ :=
  ⟨!![2,3,0;0,1,0;0,2,3], !![3,1,0;0,1,0;0,1,2], by decide, by decide⟩

private def evalB : Qˣ :=
  ⟨!![0,1,4;0,2,1;2,4,4], !![4,2,3;2,2,0;1,2,0], by decide, by decide⟩

private theorem modFive_gen (i : Bool) :
    modFive (FreeGroup.of i) = if i then evalB else evalA := by
  apply Units.ext
  change (rho (foldFree (FreeGroup.of i))).val.map evalFive = _
  rw [rho_foldFree_of]
  have ht : evalFive t = 2 := by simp [evalFive, t, LaurentPolynomial.eval₂_T, parameterFive]
  have hu : evalFive (LaurentPolynomial.T (-1)) = 3 := by
    simp [evalFive, LaurentPolynomial.eval₂_T]
    rfl
  have hu₂ : evalFive (LaurentPolynomial.T (-2)) = 4 := by
    rw [show (LaurentPolynomial.T (-2) : R) = LaurentPolynomial.T (-1)^2 by
      rw [LaurentPolynomial.T_pow]; norm_num, map_pow, hu]
    decide
  cases i <;> apply Matrix.ext <;> intro j k <;> fin_cases j <;> fin_cases k <;>
    simp [foldMatrix, Matrix.map_apply, evalA, evalB, ht, hu, hu₂] <;> decide

private def evalC : Qˣ :=
  ⟨!![0,2,0;3,0,0;2,4,4], !![0,2,0;3,0,0;2,4,4], by decide, by decide⟩

private def evalCA : Qˣ :=
  ⟨!![3,1,0;1,4,0;4,2,1], !![4,4,0;4,3,0;1,3,1], by decide, by decide⟩

private def evalCAA : Qˣ :=
  ⟨!![2,3,0;3,0,0;2,1,1], !![0,2,0;2,2,0;3,4,1], by decide, by decide⟩

private def evalCAAB : Qˣ :=
  ⟨!![2,0,2;3,1,1;2,0,0], !![0,0,3;2,1,4;3,0,2], by decide, by decide⟩

private theorem modFive_c : modFive c = evalC := by
  change modFive ⁅FreeGroup.of false, FreeGroup.of true⁆ = _
  rw [map_commutatorElement, modFive_gen, modFive_gen]
  apply Units.ext
  decide

private theorem modFive_ca : modFive (wordThree false) = evalCA := by
  change modFive ⁅c,FreeGroup.of false⁆ = _
  rw [map_commutatorElement, modFive_c, modFive_gen]
  apply Units.ext
  decide

private theorem modFive_caa : modFive (wordFour (false,false)) = evalCAA := by
  change modFive ⁅wordThree false,FreeGroup.of false⁆ = _
  rw [map_commutatorElement, modFive_ca, modFive_gen]
  apply Units.ext
  decide

private theorem modFive_caaa : modFive (blindWord 0) = evalCA⁻¹ := by
  change modFive ⁅wordFour (false,false),FreeGroup.of false⁆ = _
  rw [map_commutatorElement, modFive_caa, modFive_gen]
  apply Units.ext
  decide

private theorem modFive_caab : modFive (wordFive ((false,false),true)) = evalCAAB := by
  change modFive ⁅wordFour (false,false),FreeGroup.of true⁆ = _
  rw [map_commutatorElement, modFive_caa, modFive_gen]
  apply Units.ext
  decide

private theorem modFive_caaba :
    modFive (correctionBasis 0) = ⁅evalCAAB,evalA⁆ := by
  change modFive ⁅wordFive ((false,false),true),FreeGroup.of false⁆ = _
  rw [map_commutatorElement, modFive_caab, modFive_gen]
  rfl

/-- The cubic-blind witness has nonidentity integral Laurent matrix. -/
theorem witness_integral_nontrivial : rho (foldFree witness) ≠ 1 := by
  intro h
  have e : modFive witness = 1 := by simp [modFive, h]
  rw [witness, map_mul, map_pow, map_inv, modFive_caaa, modFive_caaba] at e
  have entry := congrArg (fun m : Qˣ => m.val 0 1) e
  exact (by decide : (((evalCA⁻¹)^ (6 : ℕ) * ⁅evalCAAB,evalA⁆⁻¹ : Qˣ).val 0 1) ≠ (1 : Q) 0 1)
    entry

end ModFive

end Burau4.CubicJet

import Proofs.FirstJet
import Proofs.SecondJetCollection

/-! Taylor coefficients of order two at t = −1 on the lower central series.
Using two dual variables realizes a quadratic truncation over the integers:
the εδ coefficient of f(−1+ε+δ) is twice the quadratic Taylor coefficient. -/
namespace Burau4.SecondJet

open scoped commutatorElement
open FirstJet (F a b c d e layer)

abbrev Coeff := DualNumber (DualNumber ℤ)
abbrev J := Matrix (Fin 3) (Fin 3) Coeff
local instance : DecidableEq (DualNumber ℤ) := inferInstanceAs (DecidableEq (ℤ × ℤ))
local instance : DecidableEq Coeff := inferInstanceAs (DecidableEq (DualNumber ℤ × DualNumber ℤ))

private def coef (p q r : ℤ) : Coeff := ((p,q),(q,2*r))
def parameter : Coeffˣ := ⟨coef (-1) 1 0, coef (-1) (-1) (-1), by decide, by decide⟩

noncomputable def eval : R →+* Coeff := LaurentPolynomial.eval₂ (Int.castRingHom Coeff) parameter
noncomputable def jet : F →* Jˣ := (Units.map (eval.mapMatrix (m := Fin 3)).toMonoidHom).comp (rho.comp foldFree)

private def A : Jˣ :=
  ⟨!![coef 1 1 1, coef (-1) (-1) (-1), 0;
    0, 1, 0;
    0, coef (-1) 1 0, coef 1 (-1) 0],
   !![coef 1 (-1) 0, 1, 0;
    0, 1, 0;
    0, 1, coef 1 1 1], by decide, by decide⟩

private def B : Jˣ :=
  ⟨!![0, coef (-1) (-2) (-3), coef 1 2 3;
    0, coef 1 1 1, coef 0 (-2) (-1);
    coef (-1) 1 0, coef (-1) 0 0, coef 2 (-1) 0],
   !![coef 2 (-1) 0, coef 1 1 1, coef (-1) (-1) (-1);
    coef 0 2 (-1), coef 1 1 1, 0;
    1, coef 1 1 1, 0], by decide, by decide⟩

private def C : Jˣ :=
  ⟨!![coef 1 4 16, coef 0 6 21, 0;
    coef 0 0 (-6), coef 1 (-2) (-5), 0;
    coef 0 6 (-3), coef 0 6 3, coef 1 (-2) 1],
   !![coef 1 (-4) 0, coef 0 (-6) (-9), 0;
    coef 0 0 6, coef 1 2 9, 0;
    coef 0 (-6) 15, coef 0 (-6) 9, coef 1 2 3], by decide, by decide⟩

private def D : Jˣ :=
  ⟨!![coef 1 0 (-6), coef 0 (-6) (-51), 0;
    0, coef 1 0 6, 0;
    coef 0 0 6, coef 0 (-6) (-9), 1],
   !![coef 1 0 6, coef 0 6 51, 0;
    0, coef 1 0 (-6), 0;
    coef 0 0 (-6), coef 0 6 9, 1], by decide, by decide⟩

private def E : Jˣ :=
  ⟨!![coef 1 (-6) (-33), coef 0 (-6) (-39), coef 0 6 33;
    coef 0 0 30, coef 1 0 30, coef 0 0 (-18);
    coef 0 (-6) 9, coef 0 (-6) 3, coef 1 6 3],
   !![coef 1 6 33, coef 0 6 39, coef 0 (-6) (-33);
    coef 0 0 (-30), coef 1 0 (-30), coef 0 0 18;
    coef 0 6 (-9), coef 0 6 (-3), coef 1 (-6) (-3)], by decide, by decide⟩

private theorem jet_gen (i : Bool) : jet (FreeGroup.of i) = if i then B else A := by
  apply Units.ext
  change ((rho (foldFree (FreeGroup.of i))).val.map eval) = _
  rw [rho_foldFree_of]
  have ht : eval t = coef (-1) 1 0 := by simp [eval,t,LaurentPolynomial.eval₂_T,parameter]
  have hu : eval (LaurentPolynomial.T (-1)) = coef (-1) (-1) (-1) := by
    simp [eval,LaurentPolynomial.eval₂_T]
    rfl
  have hu₂ : eval (LaurentPolynomial.T (-2)) = coef 1 2 3 := by
    rw [show (LaurentPolynomial.T (-2) : R) = LaurentPolynomial.T (-1) ^ 2 by
      rw [LaurentPolynomial.T_pow]; norm_num, map_pow, hu]
    decide
  cases i <;> apply Matrix.ext <;> intro j k <;> fin_cases j <;> fin_cases k <;>
    simp [foldMatrix, Matrix.map_apply, A, B, ht, hu, hu₂] <;> decide

private theorem jet_c : jet c = C := by
  rw [show c = ⁅a,b⁆ from rfl, map_commutatorElement, jet_gen, jet_gen]
  apply Units.ext; decide

private theorem jet_d : jet d = D := by
  rw [show d = ⁅c,a⁆ from rfl, map_commutatorElement, jet_c, jet_gen]
  apply Units.ext; decide

private theorem jet_e : jet e = E := by
  rw [show e = ⁅c,b⁆ from rfl, map_commutatorElement, jet_c, jet_gen]
  apply Units.ext; decide

abbrev Coordinates := Multiplicative (Fin 5 → ℤ)

private theorem coef_add (p r q s : ℤ) : coef p 0 r + coef q 0 s = coef (p+q) 0 (r+s) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> first | rfl | change 2*r + 2*s = 2*(r+s); ring
private theorem coef_mul (p r q s : ℤ) : coef p 0 r * coef q 0 s = coef (p*q) 0 (p*s+r*q) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · rfl
  · change p*0 + 0*q = 0; ring
  · change p*0 + 0*q = 0; ring
  · change (p*(2*s)+0*0) + (0*0+(2*r)*q) = 2*(p*s+r*q); ring

private def tangentMatrix (p : Coordinates) : J :=
  let v := p.toAdd
  !![coef 1 0 (-6*v 1 + 6*v 2 + 12*v 4), coef 0 0 (18*v 0 - 24*v 1 + 6*v 2 - 12*v 3 + 12*v 4), coef 0 0 (6*v 1 - 6*v 2 - 12*v 4);
    coef 0 0 (-24*v 2), coef 1 0 (-12*v 1 - 24*v 2), coef 0 0 (24*v 2);
    coef 0 0 (-18*v 1 - 18*v 2 + 12*v 4), coef 0 0 (-6*v 0 - 48*v 1 - 18*v 2 - 12*v 3 + 12*v 4), coef 1 0 (18*v 1 + 18*v 2 - 12*v 4)]

private def tangentHom : Coordinates →* J where
  toFun := tangentMatrix
  map_one' := by decide
  map_mul' p q := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [tangentMatrix, Matrix.mul_apply, Fin.sum_univ_three, coef_add, coef_mul] <;>
      congr 1 <;> ring

/-- Integral coordinates for the quadratic coefficient on the fourth layer. -/
def tangent : Coordinates →* Jˣ := tangentHom.toHomUnits

theorem tangent_injective : Function.Injective tangent := by
  intro p q he
  have h (i j : Fin 3) := congrArg (fun m : Jˣ => (m.val i j).snd.snd) he
  have h10 := h 1 0
  have h11 := h 1 1
  have h00 := h 0 0
  have h01 := h 0 1
  have h21 := h 2 1
  change 2*(-24*p.toAdd 2) = 2*(-24*q.toAdd 2) at h10
  change 2*(-12*p.toAdd 1 - 24*p.toAdd 2) = 2*(-12*q.toAdd 1 - 24*q.toAdd 2) at h11
  change 2*(-6*p.toAdd 1 + 6*p.toAdd 2 + 12*p.toAdd 4) = 2*(-6*q.toAdd 1 + 6*q.toAdd 2 + 12*q.toAdd 4) at h00
  change 2*(18*p.toAdd 0 - 24*p.toAdd 1 + 6*p.toAdd 2 -12*p.toAdd 3 +12*p.toAdd 4) =
    2*(18*q.toAdd 0 -24*q.toAdd 1 +6*q.toAdd 2 -12*q.toAdd 3 +12*q.toAdd 4) at h01
  change 2*(-6*p.toAdd 0 -48*p.toAdd 1 -18*p.toAdd 2 -12*p.toAdd 3 +12*p.toAdd 4) =
    2*(-6*q.toAdd 0 -48*q.toAdd 1 -18*q.toAdd 2 -12*q.toAdd 3 +12*q.toAdd 4) at h21
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases i
  · change p.toAdd 0 = q.toAdd 0; omega
  · change p.toAdd 1 = q.toAdd 1; omega
  · change p.toAdd 2 = q.toAdd 2; omega
  · change p.toAdd 3 = q.toAdd 3; omega
  · change p.toAdd 4 = q.toAdd 4; omega

private def vec (i j k l m : ℤ) : Coordinates := Multiplicative.ofAdd ![i,j,k,l,m]

private theorem bracket4 (x y : Bool) :
    jet ⁅if x then e else d, FreeGroup.of y⁆ = tangent (match x,y with
    | false,false => vec 1 0 0 0 0
    | false,true => vec 0 1 0 0 0
    | true,false => vec 0 1 0 (-3) 3
    | true,true => vec 0 0 1 0 0) := by
  cases x <;> cases y <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    <;> rw [map_commutatorElement]
  all_goals first | rw [jet_e,jet_gen] | rw [jet_d,jet_gen]
  all_goals apply Units.ext; decide

private def fiveVec (x y z : Bool) : Coordinates := match x,y,z with
  | false,false,false | true,true,true => 1
  | false,false,true => vec 0 0 0 (-2) 0
  | true,true,false => vec 0 0 0 0 (-2)
  | _,_,false => vec 0 0 0 1 0
  | _,_,true => vec 0 0 0 0 1

private theorem bracket5 (x y z : Bool) :
    jet (wordFive ((x,y),z)) = tangent (fiveVec x y z) := by
  change jet ⁅⁅if x then e else d, FreeGroup.of y⁆, FreeGroup.of z⁆ = _
  rw [map_commutatorElement,bracket4,jet_gen]
  cases x <;> cases y <;> cases z <;> apply Units.ext <;> decide

theorem quadratic_mixed_nontrivial : jet (wordFive ((false,true),false)) ≠ 1 := by
  rw [bracket5, ← tangent.map_one]
  exact tangent_injective.ne (by decide)

theorem quadratic_same_letter : jet (wordFive ((false,false),false)) = 1 :=
  (bracket5 false false false).trans tangent.map_one

/-- The quadratic specialization kills every commutator of weight at least six. -/
theorem kills_sixth : layer 5 ≤ jet.ker := by
  rw [generate_six]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨⟨⟨⟨x,y⟩,z⟩,i⟩,rfl⟩
  change jet ⁅wordFive ((x,y),z), FreeGroup.of i⁆ = 1
  rw [map_commutatorElement,bracket5,jet_gen]
  cases x <;> cases y <;> cases z <;> cases i <;> apply Units.ext <;> decide

private abbrev LastTwo := Multiplicative (ℤ × ℤ)
private def tail : LastTwo →* Coordinates where
  toFun p := vec 0 0 0 p.toAdd.1 p.toAdd.2
  map_one' := by decide
  map_mul' p q := by
    apply Multiplicative.toAdd.injective; funext i; fin_cases i <;> rfl

/-- Integral parameters for the two independent weight-five matrix directions. -/
def fifthTangent : LastTwo →* Jˣ := tangent.comp tail

private theorem tail_injective : Function.Injective tail := by
  intro p q h
  exact Multiplicative.toAdd.injective (Prod.ext
    (congrArg (fun v : Coordinates => v.toAdd 3) h) (congrArg (fun v : Coordinates => v.toAdd 4) h))

theorem fifthTangent_injective : Function.Injective fifthTangent := tangent_injective.comp tail_injective

/-- Quadratic coordinates of a basic weight-five commutator. -/
def wordFiveCoord (x y z : Bool) : Multiplicative (ℤ × ℤ) :=
  Multiplicative.ofAdd ((fiveVec x y z).toAdd 3, (fiveVec x y z).toAdd 4)

theorem jet_wordFive_eq_fifthTangent (x y z : Bool) :
    jet (wordFive ((x,y),z)) = fifthTangent (wordFiveCoord x y z) := by
  rw [bracket5]
  change tangent (fiveVec x y z) = tangent (tail (wordFiveCoord x y z))
  apply congrArg tangent
  cases x <;> cases y <;> cases z <;> decide

private theorem vec5_in (x y z : Bool) : fiveVec x y z ∈ tail.range := by
  cases x <;> cases y <;> cases z <;>
    first | exact ⟨Multiplicative.ofAdd (0,0),by decide⟩ | exact ⟨Multiplicative.ofAdd (-2,0),rfl⟩ |
      exact ⟨Multiplicative.ofAdd (1,0),rfl⟩ | exact ⟨Multiplicative.ofAdd (0,1),rfl⟩ |
      exact ⟨Multiplicative.ofAdd (0,-2),rfl⟩

private theorem fifth_upper : layer 4 ≤ fifthTangent.range.comap jet := by
  apply layer_le _ generate_five
  · rintro ⟨⟨x,y⟩,z⟩
    obtain ⟨v,hv⟩ := vec5_in x y z
    exact ⟨v, (congrArg tangent hv).trans (bracket5 x y z).symm⟩
  · intro w hw
    change jet w ∈ fifthTangent.range
    rw [show jet w = 1 from kills_sixth hw]
    exact Subgroup.one_mem _

private theorem fifth_member (x y z : Bool) : wordFive ((x,y),z) ∈ layer 4 := by
  rw [generate_five]
  exact Subgroup.subset_normalClosure ⟨_,rfl⟩

private theorem fourth_member (x y : Bool) : wordFour (x,y) ∈ layer 3 := by
  rw [generate_four]
  exact Subgroup.subset_normalClosure ⟨_,rfl⟩

private def axis (i : Fin 5) : Coordinates := Multiplicative.ofAdd (fun j => if j = i then 1 else 0)

private theorem axis_fifth (z : Bool) :
    tangent (axis (if z then 4 else 3)) ∈ (layer 4).map jet := by
  refine ⟨wordFive ((false,true),z),fifth_member false true z,?_⟩
  rw [bracket5]
  cases z <;> apply congrArg tangent <;> decide

/-- The image of γ₅ under the quadratic specialization is free abelian on
the two weight-five directions [[[[a,b],a],b],a] and [[[[a,b],a],b],b]. -/
theorem image_fifth : (layer 4).map jet = fifthTangent.range := by
  apply le_antisymm (Subgroup.map_le_iff_le_comap.mpr fifth_upper)
  rintro _ ⟨p,rfl⟩
  have h : tail p = axis 3^p.toAdd.1 * axis 4^p.toAdd.2 := by
    apply Multiplicative.toAdd.injective; funext i; fin_cases i <;> simp [tail,vec,axis]
  change tangent (tail p) ∈ _
  rw [h, map_mul, map_zpow, map_zpow]
  exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (axis_fifth false) _) (Subgroup.zpow_mem _ (axis_fifth true) _)

private theorem fourth_upper : layer 3 ≤ tangent.range.comap jet := by
  apply layer_le _ generate_four
  · rintro ⟨x,y⟩
    exact ⟨_,(bracket4 x y).symm⟩
  · intro w hw
    obtain ⟨v,hv⟩ := fifth_upper hw
    exact ⟨tail v, hv⟩

private theorem axis_fourth (i : Fin 5) : tangent (axis i) ∈ (layer 3).map jet := by
  have lower : (layer 4).map jet ≤ (layer 3).map jet :=
    Subgroup.map_mono (Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup F) (show 3 ≤ 4 by decide))
  fin_cases i
  · exact ⟨wordFour (false,false),fourth_member false false,(bracket4 false false).trans (congrArg tangent (by decide))⟩
  · exact ⟨wordFour (false,true),fourth_member false true,(bracket4 false true).trans (congrArg tangent (by decide))⟩
  · exact ⟨wordFour (true,true),fourth_member true true,(bracket4 true true).trans (congrArg tangent (by decide))⟩
  · exact lower (axis_fifth false)
  · exact lower (axis_fifth true)

/-- The image of γ₄ under the quadratic specialization is free abelian
of rank five, in the explicit Laurent-matrix coordinates above. -/
theorem image_fourth : (layer 3).map jet = tangent.range := by
  apply le_antisymm (Subgroup.map_le_iff_le_comap.mpr fourth_upper)
  rintro _ ⟨p,rfl⟩
  have h : axis 0^p.toAdd 0 * axis 1^p.toAdd 1 * axis 2^p.toAdd 2 *
      axis 3^p.toAdd 3 * axis 4^p.toAdd 4 = p := by
    apply Multiplicative.toAdd.injective; funext i
    fin_cases i <;> simp [axis]
  rw [← h]
  simp only [map_mul,map_zpow]
  repeat first | apply Subgroup.mul_mem | exact Subgroup.zpow_mem _ (axis_fourth _) _


/-- The quadratic coefficient detects every nonzero class in γ₄/γ₅,
even after allowing arbitrary weight-five corrections. -/
theorem mem_fifth_of_quadratic_identity {w : F} (hw : w ∈ layer 3) (hj : jet w = 1) :
    w ∈ layer 4 := by
  obtain ⟨i,j,k,z,hz,hwz⟩ := collect_four hw
  obtain ⟨p,hp⟩ := fifth_upper hz
  change tangent (tail p) = jet z at hp
  have a₀ : jet (wordFour (false,false)) = tangent (axis 0) :=
    (bracket4 false false).trans (congrArg tangent (by decide))
  have a₁ : jet (wordFour (false,true)) = tangent (axis 1) :=
    (bracket4 false true).trans (congrArg tangent (by decide))
  have a₂ : jet (wordFour (true,true)) = tangent (axis 2) :=
    (bracket4 true true).trans (congrArg tangent (by decide))
  have coord : axis 0^i * axis 1^j * axis 2^k * tail p = 1 := by
    apply tangent_injective
    rw [hwz] at hj
    simpa only [map_mul, map_zpow, a₀, a₁, a₂, ← hp, map_one] using hj
  have hi := congrArg (fun v : Coordinates => v.toAdd 0) coord
  have hj' := congrArg (fun v : Coordinates => v.toAdd 1) coord
  have hk := congrArg (fun v : Coordinates => v.toAdd 2) coord
  simp [axis,tail,vec] at hi hj' hk
  simpa [hwz,hi,hj',hk] using hz

/-- Every integral Burau kernel word in the folding free group belongs to γ₅. -/
theorem mem_fifth_of_rho_eq_one {w : F} (hw : rho (foldFree w) = 1) : w ∈ layer 4 :=
  mem_fifth_of_quadratic_identity (FirstJet.mem_fourth_lower_central_of_rho_eq_one hw)
    (by simp [jet,hw])

private abbrev forget : Coeff →+* DualNumber ℤ := (TrivSqZeroExt.fstHom ℤ _ _).toRingHom

private theorem forget_eval (x : R) : forget (eval x) = Heisenberg.evalJet x := by
  induction x using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | C_mul_T n z =>
    have h : Units.map forget.toMonoidHom parameter = Heisenberg.parameter := by apply Units.ext; rfl
    have hp := congrArg (fun u : (DualNumber ℤ)ˣ => u.val)
      ((Units.map forget.toMonoidHom).map_zpow parameter n)
    rw [h] at hp
    simp only [eval, Heisenberg.evalJet, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, map_intCast,
      Int.coe_castRingHom]
    exact congrArg (fun r : DualNumber ℤ => (z : DualNumber ℤ) * r) hp

/-- The first dual-number coordinate is the linear Taylor specialization. -/
theorem eval_fst (x : R) : (eval x).fst = Heisenberg.evalJet x := forget_eval x

theorem first_of_quadratic_identity {w : F} (h : jet w = 1) : Heisenberg.jet w = 1 := by
  have mh := congrArg (fun u : Jˣ => u.val.map forget) h
  apply Units.ext
  apply Matrix.ext; intro i j
  have he := congrFun (congrFun mh i) j
  change forget (eval ((rho (foldFree w)).val i j)) = (Matrix.map (1 : J) forget) i j at he
  rw [forget_eval, Matrix.map_one _ (by simp) (by simp)] at he
  exact he

/-- The entire quadratic specialization has kernel between γ₆ and γ₅. -/
theorem quadratic_ker_le_fifth : jet.ker ≤ layer 4 := by
  intro w h
  apply mem_fifth_of_quadratic_identity _ h
  rw [← FirstJet.firstJet_ker]
  exact first_of_quadratic_identity h

end Burau4.SecondJet

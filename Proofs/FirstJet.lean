import Proofs.FirstJetCollection
import Proofs.Heisenberg

/-! The first-order Burau specialization detects exactly the free nilpotent
quotient of class three on the folding generators. -/
namespace Burau4.FirstJet

open scoped commutatorElement

private abbrev D := DualNumber ℤ
private abbrev J := Matrix (Fin 3) (Fin 3) D
local instance : DecidableEq D := inferInstanceAs (DecidableEq (ℤ × ℤ))
local notation "jet" => Heisenberg.jet

private def dual (x y : ℤ) : D := (x,y)

@[simp] private theorem dual_mul (a b c d : ℤ) :
    dual a b * dual c d = dual (a*c) (a*d + b*c) := rfl
@[simp] private theorem dual_add (a b c d : ℤ) :
    dual a b + dual c d = dual (a+c) (b+d) := rfl
@[simp] private theorem fst_dual (a b : ℤ) : (dual a b).fst = a := rfl
@[simp] private theorem snd_dual (a b : ℤ) : (dual a b).snd = b := rfl

private def genA : Jˣ :=
  ⟨!![dual 1 1, dual (-1) (-1), 0; 0, 1, 0; 0, dual (-1) 1, dual 1 (-1)],
   !![dual 1 (-1), 1, 0; 0, 1, 0; 0, 1, dual 1 1],
   by decide, by decide⟩

private def genB : Jˣ :=
  ⟨!![0, dual (-1) (-2), dual 1 2; 0, dual 1 1, dual 0 (-2); dual (-1) 1, -1, dual 2 (-1)],
   !![dual 2 (-1), dual 1 1, dual (-1) (-1); dual 0 2, dual 1 1, 0; 1, dual 1 1, 0],
   by decide, by decide⟩

private theorem jet_gens (i : Bool) : jet (FreeGroup.of i) = (if i then genB else genA) := by
  apply Units.ext
  change ((rho (foldFree (FreeGroup.of i))).val.map Heisenberg.evalJet) = _
  rw [rho_foldFree_of]
  have ht : Heisenberg.evalJet t = dual (-1) 1 := by
    simp [Heisenberg.evalJet, t, LaurentPolynomial.eval₂_T, Heisenberg.parameter]
    rfl
  have hu : Heisenberg.evalJet (LaurentPolynomial.T (-1)) = dual (-1) (-1) := by
    simp [Heisenberg.evalJet, LaurentPolynomial.eval₂_T]
    rfl
  have hu₂ : Heisenberg.evalJet (LaurentPolynomial.T (-2)) = dual 1 2 := by
    rw [show (LaurentPolynomial.T (-2) : R) = LaurentPolynomial.T (-1) ^ 2 by
      rw [LaurentPolynomial.T_pow]; norm_num, map_pow, hu]
    decide
  cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [foldMatrix, genA, genB, ht, hu, hu₂, Matrix.map_apply, dual] <;> decide

private abbrev Coordinates := Multiplicative (ℤ × ℤ × ℤ)

/-- Derivatives of C, D, E span a three-dimensional abelian group of
matrices of the form I + εM. Their coordinates add under multiplication. -/
private def tangentMatrix (p : Coordinates) : J :=
  let (z,u,v) := p.toAdd
  !![dual 1 (4*z - 6*v), dual 0 (6*z - 6*u - 6*v), dual 0 (6*v);
     dual 0 0, dual 1 (-2*z), dual 0 0;
     dual 0 (6*z - 6*v), dual 0 (6*z - 6*u - 6*v), dual 1 (-2*z + 6*v)]

private def tangentHom : Coordinates →* J where
  toFun := tangentMatrix
  map_one' := by decide
  map_mul' p q := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [tangentMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def tangent : Coordinates →* Jˣ := tangentHom.toHomUnits

private theorem tangent_injective : Function.Injective tangent := by
  intro p q h
  have hc := congrArg (fun m : Jˣ => (m.val 1 1).snd) h
  have he := congrArg (fun m : Jˣ => (m.val 0 2).snd) h
  have hd := congrArg (fun m : Jˣ => (m.val 2 1).snd) h
  change -2 * p.toAdd.1 = -2 * q.toAdd.1 at hc
  change 6 * p.toAdd.2.2 = 6 * q.toAdd.2.2 at he
  change 6 * p.toAdd.1 - 6 * p.toAdd.2.1 - 6 * p.toAdd.2.2 =
      6 * q.toAdd.1 - 6 * q.toAdd.2.1 - 6 * q.toAdd.2.2 at hd
  apply Multiplicative.toAdd.injective
  ext <;> omega

private abbrev pc : Coordinates := Multiplicative.ofAdd (1,0,0)
private abbrev pd : Coordinates := Multiplicative.ofAdd (0,1,0)
private abbrev pe : Coordinates := Multiplicative.ofAdd (0,0,1)

private theorem jet_c : jet c = tangent pc := by
  change jet ⁅a,b⁆ = _
  rw [map_commutatorElement, jet_gens, jet_gens]
  apply Units.ext
  decide

private theorem jet_d : jet d = tangent pd := by
  change jet ⁅c,a⁆ = _
  rw [map_commutatorElement, jet_c, jet_gens]
  apply Units.ext
  decide

private theorem jet_e : jet e = tangent pe := by
  change jet ⁅c,b⁆ = _
  rw [map_commutatorElement, jet_c, jet_gens]
  apply Units.ext
  decide

private theorem kills_fourth_layer : layer 3 ≤ Heisenberg.jet.ker := by
  apply layer_three_le
  all_goals
    change jet ⁅_,_⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    first | rw [jet_d,jet_gens] | rw [jet_e,jet_gens]
    apply Units.ext
    decide

private def endpoint : Heisenberg →* Multiplicative (ℤ × ℤ) where
  toFun p := Multiplicative.ofAdd (p.x,p.y)
  map_one' := rfl
  map_mul' _ _ := rfl

private def exponents := endpoint.comp heisenbergQuotient

private theorem exponents_of_jet_one {w : F} (hw : jet w = 1) : exponents w = 1 := by
  change endpoint (heisenbergQuotient w) = 1
  rw [Heisenberg.quotient_eq_one_of_jet_eq_one hw, map_one]

/-- The full first-order matrix at t = −1 is the identity exactly on γ₄. -/
theorem firstJet_ker : Heisenberg.jet.ker = layer 3 := by
  apply le_antisymm _ kills_fourth_layer
  intro w hw
  obtain ⟨m,n,k,u,v,z,hz,hform⟩ := collect w
  have jz : jet z = 1 := kills_fourth_layer hz
  have hw' : jet w = 1 := hw
  have hmn := exponents_of_jet_one hw'
  have ha : exponents a = Multiplicative.ofAdd (1,0) := by
    simp [exponents, endpoint, heisenbergQuotient, Heisenberg.step]
  have hb : exponents b = Multiplicative.ofAdd (0,1) := by
    simp [exponents, endpoint, heisenbergQuotient, Heisenberg.step]
  have emp (x y : Multiplicative (ℤ × ℤ)) : ⁅x,y⁆ = 1 := (Commute.all x y).commutator_eq
  rw [hform] at hmn hw'
  simp only [map_mul, map_zpow, map_commutatorElement, exponents_of_jet_one jz,
    emp, one_zpow, mul_one, ha, hb] at hmn
  have h := congrArg Multiplicative.toAdd hmn
  have hm := congrArg Prod.fst h
  have hn := congrArg Prod.snd h
  simp at hm hn
  subst m
  subst n
  simp only [zpow_zero, one_mul, map_mul, map_zpow, jet_c, jet_d, jet_e, jz, mul_one] at hw'
  have hvect : pc^k * (pd^u * pe^v) = 1 := by
    apply tangent_injective
    simpa only [map_mul, map_zpow, map_one] using hw'
  have heq := congrArg Multiplicative.toAdd hvect
  have hk := congrArg Prod.fst heq
  have hu := congrArg (fun p : ℤ × ℤ × ℤ => p.2.1) heq
  have hv := congrArg (fun p : ℤ × ℤ × ℤ => p.2.2) heq
  simp [pc,pd,pe] at hk hu hv
  simpa [hform, hk, hu, hv] using hz

/-- Every identity Laurent matrix has weight at least four in the free group. -/
theorem mem_fourth_lower_central_of_rho_eq_one {w : F} (h : rho (foldFree w) = 1) :
    w ∈ (⊤ : Subgroup F).lowerCentralSeries 3 := by
  change w ∈ layer 3
  rw [← firstJet_ker]
  show Heisenberg.jet w = 1
  simp [Heisenberg.jet, h]

end Burau4.FirstJet

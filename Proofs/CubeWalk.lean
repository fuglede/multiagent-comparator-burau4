import Proofs.CubeRoot
import Proofs.TurnLeading
import Mathlib.GroupTheory.SemidirectProduct

/-! A cyclic walk for every folding word. When z is a primitive cube root of
unity the two folding generators act by monomial matrices. The pivot
entries remember their Laurent exponents even to first order. -/
namespace Burau4.CubeWalk
open TurnDegrees NormalizedReflectionFrame LaurentPolynomial TurnCollection.Sides

abbrev Shift := Multiplicative (Fin 3)
abbrev Weights := Multiplicative (Fin 3 → ℤ)

private def rotate (x : Shift) : MulAut Weights where
  toFun p := Multiplicative.ofAdd fun i => p.toAdd (i+x.toAdd)
  invFun p := Multiplicative.ofAdd fun i => p.toAdd (i-x.toAdd)
  left_inv p := by simp
  right_inv p := by simp
  map_mul' _ _ := rfl

def action : Shift →* MulAut Weights where
  toFun := rotate
  map_one' := by ext p i; simp [rotate]
  map_mul' x y := by ext p i; simp [rotate, add_assoc]

abbrev Walk := SemidirectProduct Weights Shift action

def step : Bool → Walk
  | false => ⟨Multiplicative.ofAdd ![-1,1,0],1⟩
  | true => ⟨1,Multiplicative.ofAdd 2⟩

def walk : F →* Walk := FreeGroup.lift step

def weight (w : F) (i : Fin 3) : ℤ := (walk w).left.toAdd i
def shift (w : F) : Fin 3 := (walk w).right.toAdd

theorem weight_mul (x y : F) (i : Fin 3) :
    weight (x*y) i = weight x i + weight y (i+shift x) := by
  unfold weight
  rw [map_mul]
  rfl

theorem shift_mul (x y : F) : shift (x*y) = shift x + shift y := by simp [shift]

noncomputable section

private def scale : Fin 3 → R := ![1,1,1+T 1]

private structure Pivot (X : M) (i j : Fin 3) (n : ℤ) : Prop where
  hit : ∃ f, X i j * scale j = T n * scale i + P^2 * f
  miss : ∀ k, k ≠ j → P ∣ X i k
  other : ∀ r, r ≠ i → P ∣ X r j

private theorem Pivot.mul {X Y : M} {i j k : Fin 3} {m n : ℤ}
    (h : Pivot X i j m) (g : Pivot Y j k n) : Pivot (X*Y) i k (m+n) := by
  constructor
  · have hd : P^2 ∣ ∑ r ∈ Finset.univ.erase j, X i r * Y r k := by
      -- Only the column at k is needed here.
      apply Finset.dvd_sum
      intro r hr
      have hh := (Finset.mem_erase.mp hr).1
      rw [sq]
      exact mul_dvd_mul (h.miss r hh) (g.other r hh)
    obtain ⟨p,hp⟩ := h.hit
    obtain ⟨q,hq⟩ := g.hit
    obtain ⟨t,ht⟩ := hd
    refine ⟨X i j * q + T n * p + t * scale k,?_⟩
    rw [Matrix.mul_apply,← Finset.add_sum_erase _ _ (Finset.mem_univ j),ht,T_add]
    linear_combination X i j * hq + T n * hp
  · intro l hl
    rw [Matrix.mul_apply]
    apply Finset.dvd_sum
    intro r _
    by_cases hr : r = j
    · subst r
      exact dvd_mul_of_dvd_right (g.miss l hl) _
    · exact dvd_mul_of_dvd_left (h.miss r hr) _

  · intro l hl
    rw [Matrix.mul_apply]
    apply Finset.dvd_sum
    intro r _
    by_cases hr : r = j
    · subst r
      exact dvd_mul_of_dvd_left (h.other l hl) _
    · exact dvd_mul_of_dvd_right (g.other r hr) _

private def twisted (w : F) : M := (folded w).val.map twist

private theorem letter_a :
    twisted (FreeGroup.of false) = !![T (-1),0,0;0,T 1,0;0,0,1] ∧
    twisted (FreeGroup.of false)⁻¹ = !![T 1,0,0;0,T (-1),0;0,0,1] := by
  have ht : twist t = -T 1 := by rw [twist,t,eval₂_T,zpow_one]; rfl
  have hu : twist (T (-1)) = -T (-1) := by rw [twist,eval₂_T,zpow_neg_one]; rfl
  unfold twisted
  rw [map_inv,folded,FreeGroup.lift_apply_of]
  change (Matrix.diagonal ![-T (-1),-t,1]).map twist = _ ∧
    (Matrix.diagonal ![-t,-T (-1),1]).map twist = _
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [ht,hu]

private def B : R := S*(1+T (-1))

private theorem letter_b :
    twisted (FreeGroup.of true) = !![0,-P,B;1,0,0;0,1+T 1,P] ∧
    twisted (FreeGroup.of true)⁻¹ = !![0,1,0;-P,0,B;1+T 1,0,P] := by
  have he : E.val.map twist = !![1,0,0;0,-P,B;0,1+T 1,P] := by
    have h := atom_twisted 0
    simpa [atom,P,S,B,neg_sub] using h
  have hb : folded (FreeGroup.of true) = swap * E := by
    rw [E,← mul_assoc,swap_square,one_mul]
  have hs : swap.val.map twist = !![0,1,0;1,0,0;0,0,1] := by
    change (!![0,1,0;1,0,0;0,0,1] : M).map twist = _
    ext i j; fin_cases i <;> fin_cases j <;> simp
  unfold twisted
  rw [map_inv,hb,mul_inv_rev,swap_inv,E_inv,Units.val_mul,Units.val_mul,
    Matrix.map_mul,Matrix.map_mul,hs,he]
  simp

private theorem scale_B : B * (1 + T 1) = 1-P^2 := by
  have hh : T 1 * T (-1) = (1 : R) := by rw [← T_add]; exact T_zero
  unfold B P S
  linear_combination (-T 1 - T (-1))*hh


private def Correct (w : F) :=
  ∀ i, Pivot (twisted w) i (i + shift w) (weight w i)

private theorem generators (i : Bool) :
    Correct (FreeGroup.of i) ∧ Correct (FreeGroup.of i)⁻¹ := by
  have ha : shift (FreeGroup.of false) = 0 ∧ weight (FreeGroup.of false) = ![-1,1,0] ∧
      shift (FreeGroup.of false)⁻¹ = 0 ∧ weight (FreeGroup.of false)⁻¹ = ![1,-1,0] := by
    unfold weight; simp only [shift,walk,map_inv,FreeGroup.lift_apply_of]
    refine ⟨rfl,rfl,rfl,?_⟩
    funext j; fin_cases j <;> rfl
  have hb : shift (FreeGroup.of true) = 2 ∧ weight (FreeGroup.of true) = ![0,0,0] ∧
      shift (FreeGroup.of true)⁻¹ = 1 ∧ weight (FreeGroup.of true)⁻¹ = ![0,0,0] := by
    unfold weight; simp only [shift,walk,map_inv,FreeGroup.lift_apply_of]
    refine ⟨rfl,?_,rfl,?_⟩ <;> funext j <;> fin_cases j <;> rfl
  cases i <;> unfold Correct <;>
    simp only [ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,
      letter_a.1,letter_a.2,letter_b.1,letter_b.2] <;> constructor <;> intro i <;>
    fin_cases i <;> constructor
  all_goals first
    | solve | refine ⟨0,?_⟩; norm_num [scale]
    | solve | refine ⟨-1,?_⟩; norm_num [scale,scale_B,sub_eq_add_neg]
    | intro j; fin_cases j <;> norm_num

private theorem correct (w : F) : Correct w := by
  induction w using FreeGroup.induction_on with
  | one =>
    intro i
    have e : twisted 1 = 1 := by ext x y; simp [twisted,Matrix.one_apply]
    rw [e]; simp only [shift,weight,map_one]
    change Pivot 1 i (i+0) 0
    rw [add_zero]
    exact ⟨⟨0,by simp⟩,fun k h => by simp [Ne.symm h],
      fun k h => by simp [h]⟩
  | of b => exact (generators b).1
  | inv_of b _ => exact (generators b).2
  | mul x y hx hy =>
    intro i
    have e : twisted (x*y) = twisted x * twisted y := by simp [twisted,Matrix.map_mul]
    rw [e,weight_mul,shift_mul,← add_assoc]
    exact (hx i).mul (hy _)


/-- The nonzero pivot exponents in the first two rows must both
vanish. The shift condition holds on the mod-three cover. -/
theorem weight_zero {w : F} (h : rho (foldFree w) = 1) (hs : shift w = 0)
    (i : Fin 3) (hi : i ≠ 2) : weight w i = 0 := by
  have he : twisted w = 1 := by
    ext x y
    simp [twisted,(rho_eq_one_iff w).mp h,Matrix.one_apply]
  have hc : scale i = 1 := by fin_cases i <;> first | rfl | contradiction
  obtain ⟨f,hf⟩ := (correct w i).hit
  simp only [he,hs,add_zero,Matrix.one_apply_eq,hc,mul_one] at hf
  exact cube_jet (f := f) (g := 0) (by simpa using hf.symm)

end
end Burau4.CubeWalk

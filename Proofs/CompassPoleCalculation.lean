import Proofs.CompassPoleRoot

/-! Evaluate one column at the two sixth roots modulo seven. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


theorem root_values {u : K7ˣ} (hu : Sixth u) :
    atRoot u P = 2 ∧ atRoot u (B 0) = -(1+(↑u⁻¹ : K7)) ∧ atRoot u (C' 0) = 1+(u:K7) := by
  have hs : atRoot u Sides.S = -1 := by
    simp only [atRoot,Sides.S,map_neg,map_add,eval₂_T,zpow_one,zpow_neg_one]
    unfold Sixth at hu
    linear_combination -hu
  simp only [P,B,C',map_sub,T_zero,neg_zero,mul_one,one_mul,map_one,hs,map_mul,map_add]
  simp [atRoot,eval₂_T]
  norm_num

theorem col7_cross {u : K7ˣ} (hu : Sixth u) (x : F2) :
    column7 u (crossGen*x) = next7 u (column7 u x) ∧
    swap7 (column7 u (crossGen⁻¹*x)) = next7 u (swap7 (column7 u x)) := by
  obtain ⟨a,b,c⟩ := root_values hu
  simp [column7,X_mul,cross_X.1,cross_X.2,exch,refl,Matrix.mul_apply,
    Fin.sum_univ_three,next7,swap7,a,b,c,sub_eq_add_neg]
  ring

def run7 (u : K7ˣ) (i : ℤ) (p : Vector7) :=
  if i ≥ 0 then (next7 u)^[i.toNat] p else swap7 ((next7 u)^[(-i).toNat] (swap7 p))

theorem run7_col {u : K7ˣ} (hu : Sixth u) (i : ℤ) (x : F2) :
    column7 u (crossGen^i*x) = run7 u i (column7 u x) := by
  by_cases e : i ≥ 0
  · rw [run7,ite_eq_left e]
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = (n:ℤ) := ⟨i.toNat,by omega⟩
    clear e
    rw [Int.toNat_natCast]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_comm,zpow_add,zpow_one,mul_assoc,(col7_cross hu _).1,ih,
        Function.iterate_succ_apply']
  · rw [run7,ite_eq_right e]
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, i = -(n:ℤ) := ⟨(-i).toNat,by omega⟩
    clear e
    rw [neg_neg,Int.toNat_natCast]
    have h : swap7 (column7 u (crossGen^(-(n:ℤ))*x)) = (next7 u)^[n] (swap7 (column7 u x)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ,neg_add_rev,zpow_add,zpow_neg_one,mul_assoc,(col7_cross hu _).2,ih,
          Function.iterate_succ_apply']
    exact congrArg swap7 h

def corner7 (u : K7ˣ) (i k j l : ℤ) : K7 :=
  (run7 u (-i) (diag7 u k (run7 u (i-j) (diag7 u l (run7 u j (1,0,0)))))).1

theorem nonzero7 {u : K7ˣ} (hu : Sixth u) {i j k l : ℤ}
    (h : accepts (vec (generator i k*generator j l))) :
    corner7 u i k j l ≠ 0 := by
  have e := at_sixth hu h
  change (column7 u _).1 ≠ 0 at e
  have h0 : column7 u 1 = (1,0,0) := by simp [column7,X_one]
  simp only [generator,mul_assoc] at e
  rw [← mul_assoc (crossGen^i),← zpow_add,← sub_eq_add_neg,run7_col hu,diag7_col,run7_col hu,
    diag7_col,← mul_one (crossGen^j),run7_col hu,h0] at e
  exact e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole

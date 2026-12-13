import Proofs.CompassBeaconThin

/-! On the displacement line the normalized action multiplies by its determinant. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {g : F2} {k : ℤ}

theorem rank_action {A : M} {s : R} (p : s≠0) (u v : Vec)
    (a : s • A=s • (1:M)+vecMulVec u v) : A *ᵥ u=A.det • u := by
  have t := congrArg Matrix.det a
  rw [det_smul,Fintype.card_fin,rank_det] at t
  have e : s*A.det=s+v ⬝ᵥ u := by
    apply mul_left_cancel₀ (pow_ne_zero 2 p)
    linear_combination t
  have w := congrArg (fun B : M => B *ᵥ u) a
  have z : vecMulVec u v *ᵥ u=(v ⬝ᵥ u) • u := by
    funext j
    simp [vecMulVec_apply,mulVec,dotProduct,Fin.sum_univ_three]
    ring
  rw [smul_mulVec,add_mulVec,smul_mulVec,one_mulVec,z,← add_smul,← e,← smul_smul] at w
  funext i
  exact mul_left_cancel₀ p (congrFun w i)

theorem Thin.motion (t : Thin g k) (v : Vec) :
    move g k (move g k v-v)=(T (6*k):R) • (move g k v-v) := by
  obtain ⟨s,p,u,w⟩ := t
  have h := w v
  simp only [← Y_action] at w
  obtain ⟨l,a⟩ := rank_decompose u w
  have z := rank_action p u l a
  rw [Y_det] at z
  obtain ⟨b,e⟩ := h
  have r := congrArg (fun y => Y g k *ᵥ y) e
  rw [mulVec_smul,mulVec_smul,z,smul_comm b,← e,smul_comm (T (6*k):R),Y_action] at r
  funext i
  exact mul_left_cancel₀ p (congrFun r i)



theorem Thin.recurs (t : Thin g k) : Recurs g k := by
  intro x v
  have r := congrArg (read x) (t.motion v)
  simp only [move,mulVec_sub,mulVec_smul,read,dotProduct_sub,dotProduct_smul,
    smul_eq_mul] at r
  simp only [mul_sub,← mul_assoc,← T_add,show 2*k+2*k=4*k by omega,
    show 6*k+2*k=8*k by omega] at r
  apply mul_left_cancel₀ (peak_T (4*k)).ne
  simp only [read,mul_add,mul_neg,← mul_assoc,← T_add,
    show 4*k+4*k=8*k by omega,show 4*k+ -2*k=2*k by omega,show 4*k+2*k=6*k by omega]
  linear_combination r
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

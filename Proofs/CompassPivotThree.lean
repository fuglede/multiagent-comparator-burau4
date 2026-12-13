import Proofs.CompassPivotNil

/-! For a determinant-one isometry the ordinary trace detects the identity. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open NormalizedReflectionFrame

theorem cube_error {K : Type*} [CommRing K] [Nontrivial K] (G : (Matrix (Fin 3) (Fin 3) K)ˣ)
    (hd : G.val.det = 1) (ht : G.val.trace = 3) (hs : G⁻¹.val.trace = 3) :
    (G.val-1)^3 = 0 := by
  have he : (-G).val.det = -1 := by rw [Units.val_neg,det_neg,hd,Fintype.card_fin]; ring
  have hh := Matrix.aeval_self_charpoly (-G).val
  rw [OddCharpoly.charpoly_of_det_neg_one _ he,inv_neg,Units.val_neg,Units.val_neg,
    trace_neg,trace_neg,ht,hs] at hh
  simp only [map_one,map_add,map_sub,map_mul,map_pow,aeval_X,map_neg,map_ofNat] at hh
  calc
    _ = -((-G.val)^3 - -3 * (-G.val)^2 - -3 * -G.val + 1) := by noncomm_ring
    _ = 0 := by rw [hh,neg_zero]

theorem trace_three {G : Mˣ} (hi : G ∈ isometries) (hd : G.val.det = 1) :
    G.val.trace = 3 ↔ G = 1 := by
  refine ⟨fun h => unipotent hi (cube_error G hd h ?_),fun h => by simp [h]⟩
  rw [trace_inv_eq G hi,h,map_ofNat]

end
end Burau4.Compass.Pivot

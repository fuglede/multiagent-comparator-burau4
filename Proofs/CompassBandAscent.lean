import Proofs.CompassBandCriterion

/-! Compare two ascents using the same affine reference line. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven NormalizedReflectionFrame

def residual (m : ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | r, s::l => (s-r) :: residual m (r+m) l

theorem label_ascent (p : List ℤ) : label (ascent p) = ascent (stairs p) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change (i+2*(stats p).a,true)::label (ascent p) = _
    rw [stats_sum,ih,stairs]; rfl

theorem ascent_height (p : List ℤ) : heightSum (ascent p) = p.length := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change heightSum (ascent p) + 1 = _
    rw [ih,List.length_cons,Nat.cast_succ]

theorem slide_ascent (m r : ℤ) (p : List ℤ) : slide m r (ascent p) = ascent (residual m r p) := by
  induction p generalizing r with
  | nil => rfl
  | cons i p ih =>
    change (i-r,true)::slide m (r+m) (ascent p) = _
    rw [ih,residual]; rfl

def representative (p : List ℤ) := Signal.embed (FreeGroup.mk (ascent p))

theorem ascent_reduced (p : List ℤ) : FreeGroup.IsReduced (ascent p) := by
  induction p with
  | nil => simp [FreeGroup.IsReduced,ascent]
  | cons i p ih =>
    cases p with
    | nil => simp [FreeGroup.IsReduced,ascent]
    | cons j p => exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl,ih⟩

theorem rep_inj : Function.Injective representative := by
  intro p q h
  have he := congrArg FreeGroup.toWord (embed_injective h)
  rw [FreeGroup.toWord_mk,FreeGroup.toWord_mk,
    FreeGroup.isReduced_iff_reduce_eq.mp (ascent_reduced p),
    FreeGroup.isReduced_iff_reduce_eq.mp (ascent_reduced q)] at he
  simpa [ascent,Function.comp_def] using congrArg (List.map Prod.fst) he

theorem plain_ascent (m r : ℤ) (p : List ℤ) :
    plain (ascent (residual m r (stairs p))) =
    axisGen^r * shear m ((axisGen^(2*p.sum))⁻¹ * representative p) *
      (axisGen^(r+m*p.length))⁻¹ := by
  have he : plain (label (ascent p)) = (axisGen^(2*p.sum))⁻¹ * representative p := by
    rw [representative,plain_eq,← stats_sum]
    exact (inv_mul_cancel_left _ _).symm
  rw [← he,slide_eq,label_height,ascent_height,mul_inv_cancel_right,label_ascent,slide_ascent]

theorem rep_transfer {p q : List ℤ} (h : pathM p = pathM q) (m r : ℤ) :
    rho (foldFree (plain (ascent (residual m r (stairs p))) *
      (plain (ascent (residual m r (stairs q))))⁻¹)) = 1 ∧
    (plain (ascent (residual m r (stairs p))) =
      plain (ascent (residual m r (stairs q))) → p = q) := by
  have hs : p.sum = q.sum := by rw [← stats_sum,← stats_sum,stats_equal h]
  have hr : rho (foldFree (representative p)) = rho (foldFree (representative q)) := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul,← map_inv,← map_mul,rho_eq_one_iff,map_mul,map_inv]
    have hu : folded (representative p) = pathM p := action_ascent p
    have hv : folded (representative q) = pathM q := action_ascent q
    rw [hu,hv,h,mul_inv_cancel]
  rw [plain_ascent,plain_ascent,hs,pathM_length h]
  constructor
  · have hh : rho (foldFree (shear m ((axisGen^(2*q.sum))⁻¹ * representative p))) =
        rho (foldFree (shear m ((axisGen^(2*q.sum))⁻¹ * representative q))) := by
      rw [← mul_inv_eq_one,← map_inv,← map_mul,← map_inv,← map_mul,← map_inv,← map_mul,shear_kernel]
      simp only [map_mul,map_inv,hr,mul_inv_cancel]
    simp only [map_mul,map_inv] at hh ⊢
    rw [hh,mul_inv_cancel]
  · intro he
    exact rep_inj (mul_left_cancel (shear_injective m (mul_left_cancel (mul_right_cancel he))))

end
end Burau4.Compass.Signal.Band

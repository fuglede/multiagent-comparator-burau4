import Proofs.CompassMinority

/-! The cyclic odd square test in the moving frame is equivalent
to one trace monomial. -/
namespace Burau4.Compass
open ReflectionWords NormalizedReflectionFrame
noncomputable section

private theorem as_odd (l : List Color) (h : l.length % 2 = 1) :
    ∃ w, eval l = odd w := by
  have he (c : Color) : ∃ w, reflection c = odd w := by
    rcases c with _|(_|_)
    · exact ⟨1,rfl⟩
    · exact ⟨FreeGroup.of false,rfl⟩
    · exact ⟨(FreeGroup.of true)⁻¹,rfl⟩
  induction l using List.twoStepInduction with
  | nil => simp at h
  | singleton c => simpa [ReflectionWords.eval] using he c
  | cons_cons c d l ih _ =>
    obtain ⟨x,hx⟩ := he c
    obtain ⟨y,hy⟩ := he d
    obtain ⟨w,hw⟩ := ih (by simp at h; omega)
    refine ⟨x * invertGenerators y * w,?_⟩
    rw [show eval (c::d::l) = reflection c * (reflection d * eval l) from rfl,hx,hy,hw,
      ← mul_assoc,odd,odd,odd,odd,map_mul,map_mul,folded_invert]
    simp only [mul_assoc]

theorem trace_move {K : Type*} [CommRing K] [IsDomain K] {G A F : Matrix (Fin 3) (Fin 3) K} (h : G * F = F * A) (hf : F.det ≠ 0) :
    G.trace = A.trace := by
  have he := congrArg (fun Z : Matrix (Fin 3) (Fin 3) K => (Z * F.adjugate).trace) h
  simp only [mul_assoc G,Matrix.mul_adjugate,mul_smul_comm,mul_one,
    Matrix.trace_mul_cycle F,Matrix.adjugate_mul,smul_mul_assoc,one_mul,Matrix.trace_smul,
    smul_eq_mul] at he
  exact mul_left_cancel₀ hf he

theorem trace_pencil {l : List Bool} (hc : Closed l) :
    incl (pencil l).trace = u^high l * (eval (route none l)).val.trace := by
  have he := transfer none l
  rw [(closed_iff _ _).mp hc,← high_eq none hc,← smul_mul_assoc] at he
  have hh := trace_move he (frame_det _)
  rw [Matrix.trace_smul,smul_eq_mul] at hh
  rw [hh]
  change incl _ = ((pencil l).map incl).trace
  simp [Matrix.trace]

theorem trace_iff {l : List Bool} (hc : Closed l) (ho : l.length % 2 = 1) :
    (pencil l).trace = Polynomial.X ^ high l ↔ pencil l ^ 2 = scalar (high l * 2) := by
  rw [← power_iff none hc 2,← incl_injective.eq_iff,trace_pencil hc,map_pow,incl_X]
  obtain ⟨w,hw⟩ := as_odd (route none l) (by rwa [route_length])
  rw [hw,← folded_half_turn,← rho_eq_one_iff,← HalfTurnTrace.trace_iff_kernel]
  exact ⟨fun h => mul_left_cancel₀ (pow_ne_zero _ (left_ne_zero_of_mul_eq_one uz))
    (h.trans (mul_one _).symm),fun h => by rw [h,mul_one]⟩

end
end Burau4.Compass

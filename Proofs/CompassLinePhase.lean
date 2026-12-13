import Proofs.CompassLineNorm
import Proofs.CompassPhaseCriteria

/-! The link of a return is a signed shift of 1-X+X². The
integer scan fixes the shift, and equality suffices for a return. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

theorem degree_disc : disc.natDegree = 2 := by
  have he : (1-X : ℤ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  rw [disc,natDegree_add_eq_right_of_natDegree_lt (by simp; omega),natDegree_X_pow]

theorem reflect_disc : reflect 2 disc = disc := by
  have hx : reflect 2 (X : ℤ[X]) = X := by
    simpa [revAt_le (by decide : 1 ≤ 2)] using (reflect_monomial (R := ℤ) 2 1)
  simp [disc,reflect_add,reflect_sub,reflect_one,hx,reflect_monomial,revAt_le]
  ring

variable {m : List Bool} {p : ℤ[X]}

theorem link_degree (h : link m = p * disc) : p.natDegree ≤ m.length := by
  have hn : link m ≠ 0 := bridge_left_ne _ _
  rw [h] at hn
  have he : (link m).natDegree ≤ m.length+2 := bridge_degree _ _ _
  rw [h,natDegree_mul (left_ne_zero_of_mul hn) disc_ne,degree_disc] at he
  omega

theorem return_link (h : link m = p * disc) :
    Carries m true ↔ p * reflect m.length p = X^m.length := by
  rw [carries_iff_norm,overlap_link,h,reflect_mul _ _ (link_degree h) degree_disc.le,
    reflect_disc,mul_mul_mul_comm,← pow_two,mul_left_inj' (pow_ne_zero 2 disc_ne)]

theorem carries_iff_phase (m : List Bool) :
    Carries m true ↔ ∃ a : ℕ, link m = phase m a * disc := by
  constructor
  · intro h
    let f := (pencil m * vec true) 0 0
    have hh : link m = f * disc := by
      have he := congrArg (fun A : PM => A 0 0) h.image
      rw [← overlap_link,mul_comm]
      simpa [overlap,f,Matrix.smul_apply,vec,read] using he.symm
    have hp := link_one m
    rw [hh,eval_mul,show eval (1 : ℤ) disc = 1 by simp [disc],mul_one] at hp
    have hn : f ≠ 0 := by
      intro e
      exact (pow_ne_zero _ (by decide : (-1 : ℤ) ≠ 0)) (hp.symm.trans (by simp [e]))
    have hm := congrArg (fun g : ℤ[X] => g.coeff m.length) ((return_link hh).mp h)
    simp only [mass_coeff,coeff_X_pow_self] at hm
    have hf := mass_one (link_degree hh) hn hm
    rw [hp] at hf
    exact ⟨_,hh.trans (congrArg (· * disc) hf)⟩
  · rintro ⟨a,ha⟩
    exact (return_link ha).mpr (phase_pair rfl (link_degree ha))


theorem link_phase_index {a : ℕ} (h : link m = phase m a * disc) :
    moment m = (a : ℤ)+1 := by
  have he : eval (1 : ℤ) (derivative disc) = 1 := by norm_num [disc]
  have hs : ((-1 : ℤ)^m.length)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
  rw [moment,h,derivative_mul,eval_add,eval_mul,eval_mul,he,phase_one,
    show eval (1 : ℤ) disc = 1 by simp [disc],mul_one,mul_one,mul_add,phase_deriv,← pow_two,hs]

def predictedLink (m : List Bool) := phase m ((scanMoment m).2.2.2 - 1).toNat * disc

theorem carries_iff_predicted (m : List Bool) :
    Carries m true ↔ link m = predictedLink m := by
  rw [carries_iff_phase]
  constructor
  · rintro ⟨a,ha⟩
    simpa [predictedLink,scanMoment_spec,link_phase_index ha] using ha
  · exact fun h => ⟨_,h⟩

theorem faithful_iff_predictedLink :
    Faithful ↔ ∀ m : List Bool, let w := false :: (m ++ [false])
      link w ≠ predictedLink w := by
  simp only [faithful_iff_line,carries_iff_predicted,ne_eq]

end
end Burau4.Compass.OpenSlot

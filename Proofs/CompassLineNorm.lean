import Proofs.CompassEnergySplit

/-! A scalar autocorrelation recognizes either type of line
transport. For a P return the scalar is the existing link polynomial. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def overlap (m : List Bool) (d : Bool) := read true (pencil m * vec d)

theorem overlap_link (m : List Bool) : overlap m true = link m := by
  change _ = (projector * pencil m * projector) 0 0
  rw [mul_assoc]
  simp [overlap,read,vec,Matrix.mul_apply,Fin.sum_univ_three,projector]

theorem off_energy (m : List Bool) (d : Bool) :
    let A := planePart * (pencil m * vec d)
    energy A (reflectM (2+(m.length+1)) A) =
      disc * (1+X^2) * (X^m.length * disc^2 -
        overlap m d * reflect (m.length+2) (overlap m d)) := by
  have hd := prod_degree (pencil_degree m) (vec_degree d)
  dsimp only
  rw [reflectM_mul plane_degree hd,split_energy,reflected_read hd,
    reflectM_mul (pencil_degree m) (vec_degree d),energy_path,vec_energy,overlap]
  ring

theorem carries_iff_norm (m : List Bool) (d : Bool) :
    Carries m d ↔ overlap m d * reflect (m.length+2) (overlap m d) = X^m.length * disc^2 := by
  have he := off_energy m d
  dsimp only at he
  constructor
  · intro h
    rw [Carries] at h
    rw [h,show energy 0 (reflectM (2+(m.length+1)) 0) = 0 by simp [energy]] at he
    have hn : (1+X^2 : ℤ[X]) ≠ 0 := by intro e; simpa using congrArg (eval (0 : ℤ)) e
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero disc_ne hn))).symm
  · intro h
    rw [h,sub_self,mul_zero] at he
    have hz := energy_zero (prod_degree plane_degree
      (prod_degree (pencil_degree m) (vec_degree d))) he
    apply Matrix.ext
    intro i j
    fin_cases j
    · exact hz i
    · cases d <;> simp [vec,Matrix.mul_apply,Fin.sum_univ_three]
    · cases d <;> simp [vec,Matrix.mul_apply,Fin.sum_univ_three]

theorem faithful_iff_link :
    Faithful ↔ ∀ m : List Bool, let w := false :: (m ++ [false])
      link w * reflect (w.length+2) (link w) ≠ X^w.length * disc^2 := by
  simp only [faithful_iff_line,carries_iff_norm,overlap_link,ne_eq]

end
end Burau4.Compass.OpenSlot

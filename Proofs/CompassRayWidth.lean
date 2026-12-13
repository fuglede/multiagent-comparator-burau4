import Proofs.CompassRayTest

/-! The largest X-degree of a coefficient in Y gives a sharp
separation test. A nonzero polynomial vanishing at Y = X^s has
some coefficient of X-degree at least s. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

def Width (d : ℕ) (f : Bi) := ∀ n, (f.coeff n).natDegree ≤ d
def WidthM (d : ℕ) (A : BM) := ∀ i j, Width d (A i j)

variable {d e : ℕ} {f g : Bi} {A B : BM}

theorem Width.sample_zero (h : Width d f) {k : ℕ} (hk : d < 6*k)
    (he : sample k f = 0) : f = 0 := by
  obtain ⟨g,hg⟩ := (dvd_iff_isRoot (a := (X : ℤ[X])^(6*k)) (p := f)).mpr he
  by_cases hn : g = 0
  · rw [hg,hn,mul_zero]
  have hw := h g.natTrailingDegree
  have ht : (X*g).coeff g.natTrailingDegree = 0 := by
    cases ha : g.natTrailingDegree with
    | zero => rw [coeff_X_mul_zero]
    | succ n => rw [coeff_X_mul]; exact coeff_eq_zero_of_lt_natTrailingDegree (by omega)
  rw [hg,sub_mul,coeff_sub,ht,zero_sub,natDegree_neg,coeff_C_mul,
    natDegree_mul (pow_ne_zero _ X_ne_zero) (coeff_natTrailingDegree_ne_zero.mpr hn),
    natDegree_X_pow] at hw
  omega

theorem Width.add (h : Width d f) (g' : Width d g) : Width d (f+g) := by
  intro n
  rw [coeff_add]
  exact (natDegree_add_le _ _).trans (max_le (h n) (g' n))

theorem Width.mul (h : Width d f) (g' : Width e g) : Width (d+e) (f*g) := by
  intro n
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (Nat.add_le_add (h _) (g' _))

theorem WidthM.add (h : WidthM d A) (g : WidthM d B) : WidthM d (A+B) :=
  fun i j => (h i j).add (g i j)

theorem WidthM.mul (h : WidthM d A) (g : WidthM e B) : WidthM (d+e) (A*B) := by
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  exact (((h i 0).mul (g 0 j)).add ((h i 1).mul (g 1 j))).add ((h i 2).mul (g 2 j))

theorem WidthM.shift (h : WidthM d A) (m : ℕ) : WidthM d ((X^m : Bi) • A) := by
  have hx : Width 0 (X^m) := by
    intro n
    rw [coeff_X_pow]
    split <;> simp
  intro i j
  simpa only [zero_add] using! hx.mul (h i j)

theorem insert_width {U : PM} (h : ∀ i j, (U i j).natDegree ≤ d) : WidthM d (insertX U) := by
  intro i j n
  change ((Polynomial.C (U i j)).coeff n).natDegree ≤ d
  rw [coeff_C]
  split <;> simp [h]


theorem step_width (d : Bool) : WidthM 1 (insertX (step X d)) := by
  apply insert_width
  intro i j
  simpa [pencil] using pencil_degree [d] i j

theorem projector_width : WidthM 2 (insertX projector) := by
  apply insert_width
  intro i j
  fin_cases i <;> fin_cases j <;> simp [projector]

theorem qLine_width : WidthM 2 (insertX qLine) := by
  apply insert_width
  intro i j
  fin_cases i <;> fin_cases j <;> simp [qLine,jump]

theorem plane_width {U : PM} (h : WidthM 2 (insertX U)) :
    WidthM 2 (insertX (disc • (1 : PM) - U)) := by
  apply insert_width
  intro i j
  have he := h i j 0
  change ((Polynomial.C (U i j)).coeff 0).natDegree ≤ 2 at he
  rw [coeff_C_zero] at he
  have hd : disc.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (by simp)) (by simp))
  rw [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply]
  apply (natDegree_sub_le _ _).trans
  exact max_le (by split <;> simp [hd]) he

def width (l : List Cmd) := (word 0 l).length + 2*slots l

theorem form_width (l : List Cmd) : WidthM (width l) (form l) := by
  induction l with
  | nil =>
    intro i j n
    rw [form,Matrix.one_apply]
    split <;> simp [coeff_one]
    split <;> simp
  | cons c l ih =>
    cases c with
    | fixed d =>
      rw [form,show width (.fixed d :: l) = 1 + width l by simp [width,word,slots]; omega]
      exact (step_width d).mul ih
    | grow d m =>
      rw [form,show width (.grow d m :: l) = 2 + width l by simp [width,word,slots]; omega]
      apply WidthM.mul _ ih
      cases d
      · exact (plane_width qLine_width).add (qLine_width.shift m)
      · exact projector_width.add ((plane_width projector_width).shift m)

end
end Burau4.Compass.Ray

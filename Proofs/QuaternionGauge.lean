import Proofs.QuaternionLocal

/-! Scale the third coordinate by a formal square root of the
last diagonal entry of the invariant form. -/
namespace Burau4.QuaternionCover
open NormalizedReflectionFrame LaurentNorm LaurentPolynomial
noncomputable section

abbrev Large := Matrix (Fin 3) (Fin 3) Ram

private theorem unitary (w : F) : folded w ∈ isometries := by
  have hh := isometries.mul_mem (odd_isometry w) (odd_isometry 1)
  simpa [odd,mul_assoc,swap_square] using hh

private theorem upper (w : F) (i : Fin 3) (hi : i ≠ 2) :
    (folded w).val i 2 = s * invert ((folded w⁻¹).val 2 i) := by
  let X := folded w
  let L := MatrixAnisotropyBridge.adj invert.toRingEquiv (X⁻¹).val
  have h : L * form * X⁻¹.val = form := isometries.inv_mem (unitary w)
  have he : L * form = form * X.val := by
    calc
      _ = L * form * X⁻¹.val * X.val := by rw [mul_assoc,Units.inv_mul,mul_one]
      _ = _ := by rw [h]
  have e := congrArg (fun Z : M => Z i 2) he
  rw [map_inv,mul_comm]
  change X.val i 2 = _
  fin_cases i <;> first | contradiction | simpa [form,L,MatrixAnisotropyBridge.adj] using e.symm

private def scale : Large := Matrix.diagonal ![1,1,root]

private def block (X Y : M) : Large := fun i j =>
  if i = 2 then
    if j = 2 then inc (X i j) else root * inc (X i j)
  else
    if j = 2 then root * inc (invert (Y 2 i))
    else inc (X i j)

private def scaled (w : F) : Large := block (folded w).val (folded w⁻¹).val

private theorem push (w : F) :
    scaled w * scale = scale * (folded w).val.map inc := by
  have e (i : Fin 3) (hi : i ≠ 2) :
      root * inc (invert ((folded w⁻¹).val 2 i)) * root = inc ((folded w).val i 2) := by
    rw [upper w i hi,map_mul,← root_sq,mul_right_comm]
  apply Matrix.ext
  intro i j
  rw [scale,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.map_apply]
  by_cases h : i = 2
  · subst i
    fin_cases j <;> simp [scaled,block,mul_comm]
  · have hh : ![(1 : Ram),1,root] i = 1 := by fin_cases i <;> first | rfl | contradiction
    rw [hh,one_mul]
    fin_cases j <;> simp [scaled,block,h,e i h,-map_inv]

private theorem cancel_scale {X Y : Large} (h : X * scale = Y * scale) : X = Y := by
  apply Matrix.ext
  intro i j
  have he := congrArg (fun Z : Large => Z i j) h
  simp only [scale,Matrix.mul_diagonal] at he
  fin_cases j
  · simpa using he
  · simpa using he
  · apply sub_eq_zero.mp
    apply regular
    rw [mul_comm,sub_mul,sub_eq_zero]
    exact he

def gauge : F →* Large where
  toFun := scaled
  map_one' := by
    apply cancel_scale
    rw [push,map_one,Units.val_one,one_mul]
    have h : (1 : M).map inc = 1 := by
      apply Matrix.ext; intro i j; simp [Matrix.one_apply]
    rw [h,mul_one]
  map_mul' x y := by
    apply cancel_scale
    rw [push,map_mul,Units.val_mul,Matrix.map_mul,mul_assoc _ (scaled y),push,
      ← mul_assoc (scaled x),push,mul_assoc]

theorem gauge_eq_one {w : F} (h : rho (foldFree w) = 1) : gauge w = 1 := by
  change scaled w = 1
  apply cancel_scale
  rw [push,(rho_eq_one_iff w).mp h,Units.val_one,one_mul]
  have he : (1 : M).map inc = 1 := by
    apply Matrix.ext; intro i j; simp [Matrix.one_apply]
  rw [he,mul_one]

/-- The order bound permits a zero leading coefficient. -/
def Term (w : F) (n : ℕ) (L : Mat) : Prop :=
  ∃ X : Large, gauge w = 1 + root^n • X ∧ X.map reduce = L

def direction (v : V) : Mat :=
  !![0,0,-bar v.toAdd.1;0,0,-bar v.toAdd.2;v.toAdd.1,v.toAdd.2,0]

private theorem at_entry (x : cover) (i j : Fin 3) :
    evalI ((folded x).val i j) = (affine 1 (vector x).toAdd.1 (vector x).toAdd.2) i j := by
  have h := congrArg Units.val (translation_vector x).symm
  rw [translation_val] at h
  exact congrArg (fun Z : Mat => Z i j) h

private theorem bar_neg (x : Gaussian) : bar (-x) = -bar x := by ext <;> simp [bar]

private theorem block_entry (X Y : M) (v : V) (i j : Fin 3)
    (h : evalI (X i j) = affine 1 v.toAdd.1 v.toAdd.2 i j)
    (hinv : evalI (Y 2 i) = affine 1 (-v.toAdd.1) (-v.toAdd.2) 2 i) :
    ∃ z : Ram, block X Y i j - (1 : Large) i j = root*z ∧ reduce z = direction v i j := by
  have base : ∀ i j, evalI (X i j) = (1 : Mat) i j →
      ∃ z : Ram, inc (X i j) - (1 : Large) i j = root*z ∧ reduce z = 0 := by
    intro k l e
    have hz : evalI (X k l - (1 : M) k l) = 0 := by
      rw [map_sub,e]; simp [Matrix.one_apply]
    simpa [Matrix.one_apply] using first_zero hz
  by_cases hi : i = 2
  · subst i
    by_cases hj : j = 2
    · subst j
      simp only [block,ite_true]
      exact base 2 2 (by rw [h]; rfl)
    · refine ⟨inc (X 2 j),?_,?_⟩
      · simp [block,hj,Ne.symm hj]
      · rw [reduce_inc,h]
        fin_cases j <;> simp [affine,direction] at hj ⊢
  · by_cases hj : j = 2
    · subst j
      refine ⟨inc (invert (Y 2 i)),?_,?_⟩
      · simp [block,hi]
      · rw [reduce_inc,bar_eval,hinv]
        fin_cases i <;> simp [affine,direction,bar_neg] at hi ⊢
    · have h0 : direction v i j = 0 := by
        fin_cases i <;> fin_cases j <;> simp [direction] at hi hj ⊢
      simp only [h0,block,ite_eq_right hi,ite_eq_right hj]
      apply base
      rw [h]
      fin_cases i <;> fin_cases j <;> simp [affine] at hi hj ⊢

private theorem first_entry (x : cover) (i j : Fin 3) :
    ∃ z : Ram, (gauge x - 1) i j = root*z ∧ reduce z = direction (vector x) i j := by
  have hinv := at_entry x⁻¹ 2 i
  rw [Subgroup.coe_inv,map_inv vector] at hinv
  exact block_entry (folded x).val (folded (↑x : F)⁻¹).val (vector x) i j (at_entry x i j) hinv

theorem first_term (x : cover) : Term x 1 (direction (vector x)) := by
  choose X hx he using first_entry x
  refine ⟨X,?_,Matrix.ext he⟩
  rw [pow_one,← sub_eq_iff_eq_add']
  exact Matrix.ext hx

private theorem cancel_left_scale {X Y : Large} (h : scale * X = scale * Y) : X = Y := by
  apply Matrix.ext
  intro i j
  have he := congrArg (fun Z : Large => Z i j) h
  simp only [scale,Matrix.diagonal_mul] at he
  fin_cases i
  · simpa using he
  · simpa using he
  · apply sub_eq_zero.mp
    apply regular
    rw [mul_sub,sub_eq_zero]
    exact he

theorem gauge_eq_one_iff (w : F) : gauge w = 1 ↔ rho (foldFree w) = 1 := by
  refine ⟨fun h => ?_,gauge_eq_one⟩
  have he : (folded w).val.map inc = (1 : M).map inc := by
    apply cancel_left_scale
    have hh := push w
    change scaled w = 1 at h
    rw [h,one_mul] at hh
    rw [← hh,Matrix.map_one _ inc.map_zero inc.map_one,mul_one]
  rw [rho_eq_one_iff]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact congrArg (fun Z : Large => (Z i j).re) he

def reflect : Ram ≃+* Ram where
  toFun z := ⟨invert z.re,invert z.im⟩
  invFun z := ⟨invert z.re,invert z.im⟩
  left_inv z := by apply QuadraticAlgebra.ext <;> exact invert.symm_apply_apply _
  right_inv z := by apply QuadraticAlgebra.ext <;> exact invert.symm_apply_apply _
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [show invert s = s from by simp [s,add_comm]]

open MatrixAnisotropyBridge

private theorem scale_adj : adj reflect scale = scale := by
  apply Matrix.ext
  intro i j
  have hr : reflect root = root := by
    apply QuadraticAlgebra.ext <;> simp [root,reflect]
  fin_cases i <;> fin_cases j <;> simp [scale,adj,hr]

private theorem scale_sq : scale * scale = form.map inc := by
  apply Matrix.ext
  intro i j
  rw [scale,Matrix.diagonal_mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [form,root_sq]

private theorem adj_inc (X : M) :
    adj reflect (X.map inc) = (adj invert.toRingEquiv X).map inc := by
  apply Matrix.ext
  intro i j
  change reflect (inc _) = inc (invert _)
  apply QuadraticAlgebra.ext <;> simp [inc,reflect]

theorem gauge_adjoint (w : F) : adj reflect (gauge w) = gauge w⁻¹ := by
  let X := folded w
  have h : adj invert.toRingEquiv X.val * form * X.val = form := unitary w
  have he : adj invert.toRingEquiv X.val * form = form * (folded w⁻¹).val := by
    rw [map_inv]
    calc
      _ = adj invert.toRingEquiv X.val * form * X.val * X⁻¹.val := by
        rw [mul_assoc,Units.mul_inv,mul_one]
      _ = _ := by rw [h]
  change adj reflect (scaled w) = scaled w⁻¹
  apply cancel_scale
  apply cancel_left_scale
  rw [← mul_assoc,← scale_adj,← adj_mul,push,adj_mul,scale_adj,adj_inc,
    mul_assoc,scale_sq,push,← mul_assoc,scale_sq,← Matrix.map_mul,← Matrix.map_mul,he]

end
end Burau4.QuaternionCover

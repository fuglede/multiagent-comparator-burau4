import Proofs.LaurentWidth
import Proofs.EvenFold

/-! Any nonzero-weight integral combination of left and right translates
by folding matrices is an injective operator on Laurent matrices. -/
namespace Burau4.FoldRigidity
open LaurentPolynomial TurnDegrees EvenFold NormalizedReflectionFrame
noncomputable section

private def gap : R := T 1 + 1

private theorem ends_gap : Ends gap 1 0 :=
  (ends_T 1).add ends_one (by decide) (by decide)

private theorem div_gap {f : R} (h : evalNegOne f = 0) : gap ∣ f := by
  obtain ⟨n,p,hp⟩ := exists_T_pow f
  have he : evalNegOne (Polynomial.toLaurent p) = 0 := by rw [hp,map_mul,h,zero_mul]
  have hr : p.eval (-1) = 0 := by simpa [evalNegOne,eval₂_toLaurent] using he
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr (show p.IsRoot (-1) from hr)
  have hh : gap ∣ f*T (n : ℤ) := by
    rw [← hp,hq,map_mul]
    exact ⟨Polynomial.toLaurent q, by simp [gap]⟩
  simpa [← mul_assoc,← T_add] using dvd_mul_of_dvd_left hh (T (-(n : ℤ)))

abbrev ZM := Matrix (Fin 3) (Fin 3) ℤ

def mat (x : F) := (rho (foldFree x)).val

private def zmat (x : F) := (atNegOne x).val

private theorem project_left {X : ZM} (h : X ≠ 0) :
    ∃ P : ZM, P * X ≠ 0 ∧ ∀ x, P * zmat x * X = P * X := by
  by_cases he : ∀ x, (zmat x - 1) * X = 0
  · refine ⟨1,by simpa,fun x => ?_⟩
    simpa [sub_mul,sub_eq_zero] using he x
  · push Not at he
    obtain ⟨y,hy⟩ := he
    refine ⟨_,hy,fun x => ?_⟩
    have hh : (zmat y - 1) * (zmat x - 1) = 0 := shift_square_zero y x
    rw [mul_sub,mul_one,sub_eq_zero] at hh
    rw [hh]

private theorem project_right {X : ZM} (h : X ≠ 0) :
    ∃ Q : ZM, X * Q ≠ 0 ∧ ∀ x, X * zmat x * Q = X * Q := by
  by_cases he : ∀ x, X * (zmat x - 1) = 0
  · refine ⟨1,by simpa,fun x => ?_⟩
    simpa [mul_sub,sub_eq_zero] using he x
  · push Not at he
    obtain ⟨y,hy⟩ := he
    refine ⟨_,hy,fun x => ?_⟩
    have hh : (zmat x - 1) * (zmat y - 1) = 0 := shift_square_zero x y
    rw [sub_mul,one_mul,sub_eq_zero] at hh
    rw [mul_assoc,hh]

/-- The integer index is the sum of coefficients. -/
inductive Combination (X : M) : ℤ → M → Prop
  | zero : Combination X 0 0
  | single (p q : F) : Combination X 1 (mat p * X * mat q)
  | add {n m : ℤ} {A B : M} : Combination X n A → Combination X m B →
      Combination X (n+m) (A+B)
  | neg {n : ℤ} {A : M} : Combination X n A → Combination X (-n) (-A)

private def down : M →+* ZM := evalNegOne.mapMatrix

private theorem project {X : M} {P Q : ZM}
    (hp : ∀ x, P * zmat x * down X = P * down X)
    (hq : ∀ x, P * down X * zmat x * Q = P * down X * Q)
    {n : ℤ} {Y : M} (h : Combination X n Y) :
    P * down Y * Q = n • (P * down X * Q) := by
  induction h with
  | zero => simp
  | single p q =>
    have he (x : F) : down (mat x) = zmat x := rfl
    rw [map_mul,map_mul,he,he,← mul_assoc,← mul_assoc,hp,hq,one_smul]
  | add _ _ h₁ h₂ => rw [map_add,mul_add,add_mul,h₁,h₂,add_smul]
  | neg _ ih => rw [map_neg,mul_neg,neg_mul,ih,neg_smul]

variable {n : ℤ} {X Y : M}

private theorem first (h : Combination X n 0) (hn : n ≠ 0) : down X = 0 := by
  by_contra he
  obtain ⟨P,hP,hp⟩ := project_left he
  obtain ⟨Q,hQ,hq⟩ := project_right hP
  have hh := project hp hq h
  rw [map_zero,mul_zero,zero_mul,eq_comm] at hh
  apply hQ
  apply Matrix.ext
  intro i j
  have e := congrArg (fun Z : ZM => Z i j) hh
  simpa [zsmul_eq_mul,hn] using e

private theorem divide {Z : M} (h : Combination X n Y) (e : X = gap • Z) :
    ∃ B, Y = gap • B ∧ Combination Z n B := by
  induction h with
  | zero => exact ⟨0,by simp,.zero⟩
  | single p q => exact ⟨_,by rw [e,mul_smul_comm,smul_mul_assoc],.single p q⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨A,rfl,ha⟩ := h₁
    obtain ⟨B,rfl,hb⟩ := h₂
    exact ⟨_,(smul_add gap A B).symm,ha.add hb⟩
  | neg _ ih =>
    obtain ⟨A,rfl,ha⟩ := ih
    exact ⟨_,(smul_neg gap A).symm,ha.neg⟩

private theorem next (h : Combination X n 0) (hn : n ≠ 0) :
    ∃ Z, X = gap • Z ∧ Combination Z n 0 := by
  have hh (i j : Fin 3) : ∃ z, X i j = gap*z :=
    div_gap (congrArg (fun A : ZM => A i j) (first h hn))
  choose f hf using hh
  let Z : M := f
  have he : X = gap • Z := Matrix.ext hf
  obtain ⟨B,hb,hc⟩ := divide h he
  have hg : gap ≠ 0 := by
    intro e
    have := ends_gap.hi
    simp [e] at this
  have hz : B = 0 := by
    apply Matrix.ext
    intro i j
    exact (mul_eq_zero.mp (show gap * B i j = 0 from
      congrArg (fun A : M => A i j) hb.symm)).resolve_left hg
  exact ⟨Z,he,hz ▸ hc⟩

theorem Combination.rigid (h : Combination X n 0) (hn : n ≠ 0) : X = 0 := by
  apply Matrix.ext
  intro i j
  apply ends_gap.separated (by decide)
  intro k
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    obtain ⟨Z,rfl,hZ⟩ := next h hn
    rw [pow_succ',Matrix.smul_apply,smul_eq_mul]
    exact mul_dvd_mul_left _ (ih hZ)

end
end Burau4.FoldRigidity

import Proofs.CompassGateTravel

/-! No product with at least two strictly alternating jumps can close. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

/-- Read differences of consecutive labels. This definition records the first difference. -/
inductive Zigzag : ℤ → Walk → Prop
  | start {i j : ℤ} {d e : Bool} (h : i≠j) : Zigzag (i-j) [(i,d),(j,e)]
  | more {i j q : ℤ} {d e : Bool} {w : Walk} (a : Zigzag q ((j,e)::w)) (h : i≠j)
      (b : Crest.flip q (i-j)=true) : Zigzag (i-j) ((i,d)::(j,e)::w)

variable {i j q : ℤ} {d e : Bool} {w : Walk}

theorem zig_split (a : Zigzag q ((j,e)::w)) :
    ∃ (r h p : ℤ) (x : F2), Spelling q x h True ∧
      Y ((j,e)::w)=crossGen^(-j)*(axisGen^(sign e)*x)*axisGen^p*crossGen^r := by
  induction w generalizing j q e with
  | nil => cases a
  | cons t w ih =>
    obtain ⟨i,d⟩ := t
    cases a with
    | start h =>
      refine ⟨i,_,sign d,_,.start (sub_ne_zero.mpr h),?_⟩
      rw [Y_cons,Y_cons,show Y []=1 from map_one exchange,mul_one,generator,generator,
        sub_eq_add_neg,zpow_add]
      simp only [mul_assoc]
    | @more _ _ s _ _ _ a hj b =>
      obtain ⟨r,h,p,x,u,t⟩ := ih a
      have z : best s (j-i) (sign d) := ⟨b,by cases d <;> decide⟩
      have l := u.prepend (sub_ne_zero.mpr hj) (by cases d <;> decide : sign d ≠ 0)
      rw [show (True ∧ best s (j-i) (sign d))=True by simp [z]] at l
      refine ⟨r,_,p,_,l,?_⟩
      rw [Y_cons,t,generator,sub_eq_add_neg,zpow_add]
      simp only [mul_assoc]

theorem zig_detect (a : Zigzag q ((j,e)::w)) (h : i≠j) (b : Crest.flip q (i-j)=true)
    (k : ℤ) : rho (foldFree (generator i k*Y ((j,e)::w))) ≠ 1 := by
  intro t
  obtain ⟨r,u,p,x,s,g⟩ := zig_split a
  have z : best q (i-j) (sign e) := ⟨b,by cases e <;> decide⟩
  apply s.shortcut True.intro (sub_ne_zero.mpr h) (by cases e <;> decide : sign e ≠ 0)
    z (i-r) (-k) (-p)
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul,← map_inv,← map_mul]
  let m := crossGen^(-i)*axisGen^k
  have eq : crossGen^(i-j)*(axisGen^(sign e)*x)*(axisGen^(-k)*crossGen^(i-r)*axisGen^(-p))⁻¹ =
      m⁻¹*(generator i k*Y ((j,e)::w))*m := by
    rw [g,generator]
    unfold m
    simp only [sub_eq_add_neg,zpow_add,zpow_neg]
    group
  rw [eq,map_mul,map_mul,map_mul,map_mul,map_inv,map_inv,t]
  group

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate

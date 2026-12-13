import Proofs.CompassPivotPair

/-! The conjugate of the positive triangle records one transported line. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open ReflectionWords

def triangle (i : Color) := route i (OpenSlot.cube true)

def tag (w : List Bool) :=
  route none w ++ (triangle (finish none w) ++ (route none w).reverse)

def icon (w : List Bool) := pencil w * pencil (OpenSlot.cube true) * Match.pull w

theorem cube_commutes {l r : List Bool} (h : sameLine l r true) :
    Commute (pencil (OpenSlot.cube true)) (relative l r) := by
  have he : Commute projector (relative l r) :=
    fixes_axis (u := l) (v := r) (d := true) h.fixes
  rw [OpenSlot.cube_eq,p_cube,scalar]
  exact ((Commute.one_left _).smul_left _).sub_left (he.smul_left _)

theorem sameLine.icon_eq {l r : List Bool} (h : sameLine l r true) :
    Match.lift (r.length+1) (icon l) = Match.lift (l.length+1) (icon r) := by
  have he := (cube_commutes h).eq
  have hg := congrArg (fun Z => pencil r * Z * Match.pull l) he
  dsimp only [relative] at hg
  rw [← mul_assoc (pencil r) (pencil _),← mul_assoc (pencil r) (Match.pull r * pencil l),
    ← mul_assoc (pencil r) (Match.pull r),Match.unpull,Match.right_lift,one_mul,
    mul_assoc _ (Match.pull r * pencil l),mul_assoc (Match.pull r) (pencil l),Match.unpull,
    Match.left_lift,mul_one,Match.left_lift,Match.right_lift,Match.right_lift] at hg
  exact hg.symm

private theorem eval_reverse (l : List Color) :
    ReflectionWords.eval l.reverse = (ReflectionWords.eval l)⁻¹ := by
  induction l with
  | nil => simp [ReflectionWords.eval]
  | cons i l ih =>
    have e : (reflection i)⁻¹ = reflection i :=
      (mul_eq_one_iff_eq_inv'.mp (by rw [← pow_two,reflection_square])).symm
    rw [List.reverse_cons]
    simp [ReflectionWords.eval,e] at ih ⊢
    rw [ih]

theorem tag_conjugate (w : List Bool) :
    ReflectionWords.eval (tag w) * ReflectionWords.eval (route none w) =
    ReflectionWords.eval (route none w) * ReflectionWords.eval (triangle (finish none w)) := by
  have he (l r : List Color) : ReflectionWords.eval (l++r) =
      ReflectionWords.eval l * ReflectionWords.eval r := by simp [ReflectionWords.eval]
  rw [tag,he,he,eval_reverse,mul_assoc,mul_assoc,inv_mul_cancel,mul_one]

theorem triangle_frame (i : Color) :
    u^2 • ((ReflectionWords.eval (triangle i)).val * frame i) =
      frame i * liftP (pencil (OpenSlot.cube true)) := by
  have he := transfer i (OpenSlot.cube true)
  have hc : finish i (OpenSlot.cube true) = i := by rcases i with _|(_|_) <;> rfl
  have ha : asc i (OpenSlot.cube true) = 2 := by rcases i with _|(_|_) <;> rfl
  rwa [hc,ha] at he

end
end Burau4.Compass.Pivot

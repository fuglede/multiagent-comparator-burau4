import Proofs.CompassHeightsCriterion

/-! Two crossings encode a collision between positive words on the two folding generators. -/
namespace Burau4.Compass.Heights
open Polynomial Matrix
noncomputable section

open Pivot ReflectionWords NormalizedReflectionFrame

def atom (d : Bool) : Mˣ := reflection none * reflection (some d)

theorem atom_true : atom true = folded (FreeGroup.of true) := by
  rw [atom,reflection_none,reflection_b,← mul_assoc,swap_square,one_mul]

theorem atom_false : atom false = (folded (FreeGroup.of false))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [atom,reflection_none,← mul_assoc,← reflection_a]
  exact (pow_two _).symm.trans (reflection_square _)

def positive (l : List Bool) := (l.map atom).prod

theorem positive_cons (d : Bool) (l : List Bool) :
    positive (d::l) = atom d * positive l := rfl

theorem positive_append (l r : List Bool) :
    positive (l++r) = positive l * positive r := by simp [positive]

theorem inv_ref (i : Color) : (reflection i)⁻¹ = reflection i :=
  (mul_eq_one_iff_eq_inv.mp (show reflection i * reflection i = 1 by
    rw [← pow_two,reflection_square])).symm

theorem swap_pos (l : List Bool) :
    reflection none * positive l = (positive l.reverse)⁻¹ * reflection none := by
  induction l with
  | nil => simp [positive]
  | cons d l ih =>
    rw [List.reverse_cons,positive_append,positive_cons,← mul_assoc,
      show positive [d] = atom d by simp [positive],_root_.mul_inv_rev, mul_assoc (atom d)⁻¹,← ih]
    simp only [atom,_root_.mul_inv_rev,inv_ref,mul_assoc]
    rw [← mul_assoc (reflection none) (reflection none),← pow_two,reflection_square,one_mul,
      ← mul_assoc (reflection none) (reflection none),← pow_two,reflection_square,one_mul]

def pairs (v : List Bool) : List Piece := v.map Piece.loop

def excursion (u v : List Bool) : List Piece :=
  .cross true :: (pairs u ++ .cross false :: pairs v)

def image (s : List Piece) := ReflectionWords.eval (route none (expand s))

theorem image_cons (b : Piece) (s : List Piece) :
    image (b::s) = ReflectionWords.eval (route none (emit b)) * image s := by
  have he : finish none (emit b) = none := by
    cases b with
    | loop d | cross d => cases d <;> rfl
  simp [image,expand_cons,route_append,he,ReflectionWords.eval]

theorem image_pairs (u : List Bool) (s : List Piece) :
    image (pairs u ++ s) = positive u * image s := by
  induction u with
  | nil => exact (one_mul _).symm
  | cons d u ih =>
    change image (.loop d :: (pairs u ++ s)) = _
    rw [image_cons,ih,positive_cons,mul_assoc]
    have he : ReflectionWords.eval (route none (emit (.loop d))) = atom d := by
      cases d <;> simp [emit,route,next,ReflectionWords.eval,atom]
    rw [he]


theorem image_cross (d : Bool) (s : List Piece) :
    image (.cross d :: s) = atom d * (atom (!d))⁻¹ * reflection none * image s := by
  rw [image_cons]
  apply congrArg (· * image s)
  simp only [atom,_root_.mul_inv_rev,inv_ref,mul_assoc]
  rw [← pow_two,reflection_square,mul_one]
  cases d <;> simp [emit,ReflectionWords.eval,route,next]

theorem image_loops (u : List Bool) : image (pairs u) = positive u := by
  simpa [show image [] = 1 from rfl] using image_pairs u []

theorem excursion_eq (u v : List Bool) :
    image (excursion u v) = 1 ↔
      positive (true :: v ++ [true]) = positive (false :: u.reverse ++ [false]) := by
  rw [excursion,image_cross,image_pairs,image_cross,image_loops]
  simp only [Bool.not_true,Bool.not_false,positive_append,positive_cons,
    show positive [] = 1 from rfl,mul_one]
  rw [mul_assoc,← mul_assoc (reflection none) (positive u),swap_pos]
  have hs : reflection none * (atom false * (atom true)⁻¹ * reflection none) =
      (atom false)⁻¹ * atom true := by
    simp only [atom,_root_.mul_inv_rev,inv_ref,mul_assoc]
    simp only [← mul_assoc,← pow_two,reflection_square,one_mul,mul_one]
  rw [mul_assoc _ (reflection none),← mul_assoc (reflection none),hs]
  simp only [mul_assoc]
  rw [mul_eq_one_comm,eq_comm (a := atom true * (positive v * atom true)),← inv_mul_eq_one (a := atom false * (positive u.reverse * atom false))]
  simp only [_root_.mul_inv_rev,mul_assoc]
end
end Burau4.Compass.Heights

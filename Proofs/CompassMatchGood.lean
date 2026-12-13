import Proofs.CompassMatchFourth

/-! Every pairing of two transported lines has the required three samples, including for the cleared inverse. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

theorem rating_one : rating 1 = 1 := by simpa using rating_pow 0

theorem rating_neg (p : ℤ[X]) : rating (-p) = rating p := by
  simp [rating,LaurentNorm.scalar]

theorem rating_factor (d : Bool) : rating (factor d) = 1 := by
  cases d
  · simpa [factor] using rating_pow 1
  · exact rating_one

theorem rating_out (e : Bool) : rating (out e) = 1 := by
  cases e
  · exact (rating_neg 1).trans rating_one
  · exact (rating_neg X).trans (rating_factor false)

theorem rating_eig (w : List Bool) : rating (eig w) = 1 := by
  induction w with
  | nil => exact rating_one
  | cons d w ih => rw [eig,rating_mul,rating_neg,rating_factor,ih,one_mul]

theorem fourth_eq {p q : ℤ[X]} (h : ∀ f, imaginary f → f p = f q) (hq : rating q = 1) :
    fourth (rating p) = 1 := by
  rw [← map_one fourth,← hq]
  simp only [rating,LaurentNorm.scalar,map_mul]
  exact congrArg₂ (· * ·) (h ip ip_spec) (h im im_spec)

theorem path_good (w : List Bool) (d e : Bool) :
    Good (rating (OpenSlot.read e (pencil w * OpenSlot.vec d))) := by
  apply signs_good ((signs_word _ _).mpr (signs_seed d))
  apply fourth_eq (q := factor d * eig w * out e)
  · intro f hf
    rw [← one_mul (OpenSlot.read _ _)]
    apply read_map hf
    rw [map_one,one_smul,map_mul,seed hf d,mul_smul_comm,← map_mul,eig_path hf,map_mul,mul_smul]
  · rw [rating_mul,rating_mul,rating_factor,rating_eig,rating_out,one_mul,one_mul]

theorem pull_good (w : List Bool) (d e : Bool) :
    Good (rating (OpenSlot.read e (pull w * OpenSlot.vec d))) := by
  apply signs_good (signs_pull _ _)
  rw [← one_mul (rating _),← rating_eig w,← rating_mul]
  apply fourth_eq (q := factor d * X^(w.length+1) * out e)
  · intro f hf
    apply read_map hf
    have hh := congrArg (fun M => f.mapMatrix (pull w) * M) (eig_path hf w)
    rw [← map_mul,← mul_assoc,pull_spec,lift,smul_mul_assoc,one_mul,Ray.scalar_map,
      mul_smul_comm] at hh
    rw [map_mul,seed hf d,mul_smul_comm,smul_comm,← hh,map_mul,mul_smul]
  · rw [rating_mul,rating_mul,rating_factor,rating_pow,rating_out,one_mul,one_mul]

end
end Burau4.Compass.Match

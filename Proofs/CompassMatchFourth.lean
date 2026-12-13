import Proofs.CompassMatchSamples

/-! The input lines coincide modulo X²+1. Both generators act there by signed monomials. -/
namespace Burau4.Compass.Match
open Polynomial Matrix
noncomputable section

open LaurentPolynomial

def ip := fourth.comp incl
def im := (fourth.comp invert.toRingHom).comp incl

def imaginary (f : ℤ[X] →+* G) := f X = ii ∨ f X = -ii

theorem ip_spec : imaginary ip := by
  left
  simp [ip,incl_X,value_u.2.2]

theorem im_spec : imaginary im := by
  right
  simp [im,incl_X,show invert u = z by simp [u,z,t],value_z.2.2]

def factor (d : Bool) : ℤ[X] := if d then 1 else X
def eig : List Bool → ℤ[X]
  | [] => 1
  | d :: w => -factor d * eig w

variable {f : ℤ[X] →+* G}

theorem seed (hf : imaginary f) (d : Bool) :
    f.mapMatrix (OpenSlot.vec d) = f (factor d) • f.mapMatrix (OpenSlot.vec true) := by
  apply Matrix.ext; intro i j
  change f (OpenSlot.vec d i j) = f (factor d) * f (OpenSlot.vec true i j)
  rcases hf with h|h <;> cases d <;> fin_cases i <;> fin_cases j <;>
    simp [OpenSlot.vec,factor,h] <;> decide +kernel

theorem act (hf : imaginary f) (d : Bool) :
    f.mapMatrix (step X d * OpenSlot.vec true) =
      f (-factor d) • f.mapMatrix (OpenSlot.vec true) := by
  apply Matrix.ext; intro i j
  change f ((step X d * OpenSlot.vec true : PM) i j) = f (-factor d) * f (OpenSlot.vec true i j)
  cases d <;> fin_cases i <;> fin_cases j <;>
    simp [step,OpenSlot.vec,factor,Matrix.mul_apply,Fin.sum_univ_three] <;>
    rcases hf with h|h <;> rw [h] <;> decide +kernel


theorem eig_path (hf : imaginary f) (w : List Bool) :
    f.mapMatrix (pencil w * OpenSlot.vec true) =
      f (eig w) • f.mapMatrix (OpenSlot.vec true) := by
  induction w with
  | nil => simp [pencil,eig]
  | cons d w ih =>
    rw [pencil_cons,mul_assoc,map_mul,ih,mul_smul_comm,← map_mul,act hf,eig,map_mul,mul_smul,
      smul_comm]

def out (e : Bool) : ℤ[X] := if e then -X else -1

theorem read_seed (hf : imaginary f) (e : Bool) :
    f (OpenSlot.read e (OpenSlot.vec true)) = f (out e) := by
  rcases hf with h|h <;> cases e <;> simp [OpenSlot.vec,OpenSlot.read,out,h] <;> decide +kernel

theorem read_map {A : PM} {s t : ℤ[X]} (hf : imaginary f) (e : Bool)
    (h : f s • f.mapMatrix A = f t • f.mapMatrix (OpenSlot.vec true)) :
    f (s * OpenSlot.read e A) = f (t * out e) := by
  have he (i : Fin 3) : f s * f (A i 0) = f t * f (OpenSlot.vec true i 0) :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) G => M i 0) h
  rw [map_mul,map_mul,← read_seed hf]
  cases e <;> simp only [OpenSlot.read,Bool.false_eq_true,↓reduceIte,map_add,map_mul,mul_add]
  · linear_combination f X * he 0 + he 1 + f X * he 2
  · linear_combination he 0 + he 1 + f X * he 2
end
end Burau4.Compass.Match

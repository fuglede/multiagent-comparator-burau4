import Proofs.CompassCuspLive

/-! Growing blocks as shears along transported isotropic lines. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section

open Ray (Cmd word)

structure Axis where
  v : V
  n : ℤ
  orbit : Orbit v

def Axis.label (x : Axis) := nilp x.v

def shift (d : Bool) (x : Axis) : Axis := ⟨step s d *ᵥ x.v,x.n,.turn d x.orbit⟩

def seed (d : Bool) (m : ℕ) : Axis := ⟨col d,if d then m else -(m : ℤ),.start d⟩

def axes : List Cmd → List Axis
  | [] => []
  | .fixed d :: l => (axes l).map (shift d)
  | .grow d m :: l => seed d m :: axes l

def coeff (x : Axis) : E := 2*(1+s) * x.n

def term (x : Axis) : M := coeff x • x.label

def shear (k : ℕ) (x : Axis) : M := 1 + (k : E) • term x

def prod (k : ℕ) (l : List Axis) : M := (l.map (shear k)).prod

theorem six (k m : ℕ) (d : Bool) :
    spec (pencil (List.replicate (6*(k*m)) d)) = shear k (seed d m) := by
  simp only [pencil,List.map_replicate,List.prod_replicate,map_pow,spec_step,scalar_step,
    shear,term,coeff,seed,Axis.label,← mul_smul]
  congr 2
  cases d <;> simp <;> ring

theorem shift_step (k : ℕ) (d : Bool) (x : Axis) :
    shear k (shift d x) * step s d = step s d * shear k x := by
  simp only [shear,term,coeff,Axis.label,shift,nilp_step,add_mul,mul_add,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm,mul_assoc,(inverse d).2]

theorem shift_prod (k : ℕ) (d : Bool) (l : List Axis) :
    prod k (l.map (shift d)) * step s d = step s d * prod k l := by
  induction l with
  | nil => simp [prod]
  | cons x l ih =>
    rw [List.map_cons,show prod k (shift d x :: _) = shear k (shift d x) *
      prod k (l.map (shift d)) from rfl,mul_assoc,ih,← mul_assoc,shift_step,mul_assoc]
    rfl

theorem evaluate (k : ℕ) (l : List Cmd) :
    spec (pencil (word k l)) = prod k (axes l) * spec (pencil (word 0 l)) := by
  induction l with
  | nil => simp [prod,axes,word]
  | cons c l ih =>
    cases c with
    | fixed d =>
      simp only [word,pencil_cons,map_mul,spec_step,axes,ih,← mul_assoc,shift_prod]
    | grow d m =>
      rw [word,pencil_append,map_mul,six,ih,← mul_assoc,axes,word,Nat.zero_mul,Nat.mul_zero,
        List.replicate_zero,List.nil_append]
      rfl

end
end Burau4.Compass.Cusp

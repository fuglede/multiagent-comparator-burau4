import Proofs.CompassCuspNull

/-! The nilpotent attached to a primitive isotropic column depends only on the line. Distinct axes have nonzero pairing. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section


inductive Orbit : V → Prop
  | start (d : Bool) : Orbit (col d)
  | turn (d : Bool) {v : V} : Orbit v → Orbit (step s d *ᵥ v)

variable {v w : V}

theorem Orbit.prim (h : Orbit v) : primitive v := by
  induction h with
  | start d => exact col_primitive d
  | turn d _ ih => exact primitive_step ih d

theorem Orbit.zero (h : Orbit v) : dual v ⬝ᵥ v = 0 := by
  induction h with
  | start d => exact col_zero d
  | turn d _ ih => exact null_step ih d

theorem Orbit.square (h : Orbit v) : nilp v * nilp v = 0 := by
  rw [nilp,vecMulVec_mul_vecMulVec,h.zero,zero_smul]
  apply Matrix.ext; intro i j; simp

theorem Orbit.unique (h : Orbit v) {w : V} (hp : primitive w) (hn : null w)
    (he : dual v ⬝ᵥ w = 0) : nilp v = nilp w := by
  induction h generalizing w with
  | start d =>
    obtain ⟨a,rfl⟩ := collinear hn d he
    obtain ⟨u,hu⟩ := hp
    rw [dotProduct_smul,smul_eq_mul] at hu
    exact (nilp_scale _ hu).symm
  | @turn d v h ih =>
    let t := invStep d *ᵥ w
    have ht : step s d *ᵥ t = w := by
      rw [show t = invStep d *ᵥ w from rfl,mulVec_mulVec,(inverse d).1,one_mulVec]
    have h₁ : primitive t := by
      obtain ⟨u,hu⟩ := hp
      exact ⟨u ᵥ* step s d,by rw [← dotProduct_mulVec,ht,hu]⟩
    have h₂ : null t := by
      rw [null] at hn
      rw [← ht,dotProduct_mulVec,dual_step] at hn
      exact hn
    rw [← ht,dotProduct_mulVec,dual_step] at he
    rw [← ht,nilp_step,nilp_step,ih h₁ h₂ he]

theorem Orbit.pair (hv : Orbit v) (hw : Orbit w) (hne : nilp v ≠ nilp w) :
    dual v ⬝ᵥ w ≠ 0 := fun h => hne (hv.unique hw.prim hw.zero h)

theorem scalar_step (d : Bool) (k : ℕ) :
    step s d ^ (6*k) = 1 + ((if d then 1 else -1 : E) * (2*(1+s)) * k) • nilp (col d) := by
  let c : E := (if d then 1 else -1) * (2*(1+s))
  have hs : step s d ^ 6 = 1 + c • nilp (col d) := by cases d <;> decide +kernel
  change _ = 1 + (c * k) • nilp (col d)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,pow_add,ih,hs,add_mul,one_mul,mul_add,mul_one,mul_smul_comm,smul_mul_assoc,
      (Orbit.start d).square,smul_zero,smul_zero,add_zero,Nat.cast_succ,mul_add,mul_one,add_smul]
    abel

end
end Burau4.Compass.Cusp

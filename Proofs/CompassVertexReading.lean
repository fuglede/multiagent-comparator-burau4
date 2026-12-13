import Proofs.CompassVertexCoding

/-! Vertex factors on either side leave the leading transverse pair unchanged. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven Matrix

def Read (x : F2) (n : ℕ) (u v : ℤ) := ∃ y z : R,
  X x 1 0 = delta^n*y ∧ X x 2 0 = delta^n*z ∧ mom 0 y = u ∧ mom 0 z = v

theorem Layer.read {x : F2} {n : ℕ} {A : Mat} (h : Layer x n A) :
    Read x n (A 1 0) (A 2 0) := by
  obtain ⟨W,hw,rfl⟩ := h.lift
  refine ⟨W 1 0,W 2 0,?_,?_,rfl,rfl⟩
  · simpa using congrArg (fun M : M => M 1 0) hw
  · simpa using congrArg (fun M : M => M 2 0) hw

theorem Read.left {x f : F2} {n : ℕ} {u v : ℤ} (h : Read x n u v) (hf : f ∈ H) :
    Read (f*x) n u v := by
  obtain ⟨y,z,p,q,rfl,rfl⟩ := h
  have a := vertex_of_mem hf
  have val (i j : Fin 3) : mom 0 (X f i j) = (1:Mat) i j :=
    congrArg (fun A : Mat => A i j) a.base
  refine ⟨X f 1 1*y + X f 1 2*z,X f 2 1*y + X f 2 2*z,?_,?_,?_,?_⟩
  · simp [X_mul,Matrix.mul_apply,Fin.sum_univ_three,a.side.1,p,q]; ring
  · simp [X_mul,Matrix.mul_apply,Fin.sum_univ_three,a.side.2,p,q]; ring
  · simp [(moments_mul _ _).1,val]
  · simp [(moments_mul _ _).1,val]

theorem Read.right {x f : F2} {n : ℕ} {u v : ℤ} (h : Read x n u v) (hf : f ∈ H) :
    Read (x*f) n u v := by
  obtain ⟨y,z,p,q,rfl,rfl⟩ := h
  have a := vertex_of_mem hf
  have val : mom 0 (X f 0 0) = 1 := congrArg (fun A : Mat => A 0 0) a.base
  refine ⟨y * X f 0 0,z * X f 0 0,?_,?_,?_,?_⟩
  · simp [X_mul,Matrix.mul_apply,Fin.sum_univ_three,a.side.1,a.side.2,p,mul_assoc]
  · simp [X_mul,Matrix.mul_apply,Fin.sum_univ_three,a.side.1,a.side.2,q,mul_assoc]
  · simp [(moments_mul _ _).1,val]
  · simp [(moments_mul _ _).1,val]



theorem Read.bound {x : F2} {m n : ℕ} {u v p q : ℤ} (h : Read x n u v) (hv : v ≠ 0)
    (b : Read x m p q) : m ≤ n := by
  by_contra! hh
  obtain ⟨_,z,_,e,_,ez⟩ := h
  obtain ⟨_,w,_,t,_⟩ := b
  have hd : delta^(n+1) ∣ delta^n*z :=
    e ▸ (show delta^(n+1) ∣ X x 2 0 by rw [t]; exact dvd_mul_of_dvd_left (pow_dvd_pow delta hh) _)
  rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ delta_ne),delta_iff,ez] at hd
  exact hv hd

theorem Read.unique {x y : F2} {m n : ℕ} {u v p q : ℤ} (h : Read x n u v) (hv : v ≠ 0)
    (b : Read y m p q) (hq : q ≠ 0) (e : X x = X y) : n=m ∧ u=p ∧ v=q := by
  unfold Read at b
  rw [← e] at b
  have hu : n=m := le_antisymm (Read.bound b hq h) (h.bound hv b)
  subst m
  obtain ⟨a,c,ha,hc,rfl,rfl⟩ := h
  obtain ⟨d,f,hd,hf,rfl,rfl⟩ := b
  have hn := pow_ne_zero n delta_ne
  rw [mul_left_cancel₀ hn (ha.symm.trans hd),mul_left_cancel₀ hn (hc.symm.trans hf)]
  exact ⟨rfl,rfl,rfl⟩
end
end Burau4.Compass.Signal.Band.Spectrum

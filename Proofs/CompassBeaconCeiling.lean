import Proofs.CompassBeaconGain

/-! The quadratic equation of a single square bounds growth using just two iterations. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y g z : F2} {i j k p : ℤ}

def Quadratic (g : F2) (i j : ℤ) :=
  X g+(T (i+j):R) • X g⁻¹=(T i+T j:R) • (1:M)

theorem quadratic_square (z : F2) : Quadratic (square z) 4 (-2) := by
  rw [Quadratic,split_square,inverse_action,show (4:ℤ)+ -2=2 from rfl,smul_add,
    smul_smul,smul_smul,← T_add,show (2:ℤ)+2=4 from rfl,mul_neg,← mul_assoc,← T_add,
    add_neg_cancel,T_zero,one_mul,neg_smul,add_smul]
  abel

theorem Quadratic.inv (e : Quadratic g i j) : Quadratic g⁻¹ (-i) (-j) := by
  have t := congrArg (fun A : M => (T (-i + -j):R) • A) e
  rw [smul_add,smul_smul,smul_smul,← T_add,show -i+ -j+(i+j)=0 by omega,
    T_zero,one_smul,mul_add,← T_add,← T_add,show -i+ -j+i= -j by omega,
    show -i+ -j+j= -i by omega,add_comm (T (-j):R)] at t
  rw [Quadratic,inv_inv,add_comm]; exact t

theorem Quadratic.recurrence (e : Quadratic g i j) (x : F2) (v : Vec) :
    read x (X g *ᵥ X g *ᵥ v) =
      (T i+T j)*read x (X g *ᵥ v) - T (i+j)*read x v := by
  have h := congrArg (fun A : M => read x (A *ᵥ X g *ᵥ v)) e
  simp only [add_mulVec,smul_mulVec,one_mulVec] at h
  rw [mulVec_mulVec v (X g⁻¹),← X_mul,inv_mul_cancel,X_one,one_mulVec] at h
  simp only [read,dotProduct_add,dotProduct_smul,smul_eq_mul] at h
  exact eq_sub_of_add_eq h

theorem Gain.ceiling (u : Gain x y x y g p) (e : Quadratic g i j)
    (n : X (square x)≠X (square y)) : p ≤ 2*max i j := by
  obtain ⟨_,_,_,t⟩ := edge n
  have v := t.init
  obtain ⟨r,h⟩ := u _ v
  obtain ⟨s,w⟩ := u _ r
  obtain ⟨a,_,a',_⟩ := v
  obtain ⟨b,_,b',_⟩ := r
  obtain ⟨c,_,c',_⟩ := s
  rw [height,height,a'.high_eq,b'.high_eq] at h
  rw [height,height,b'.high_eq,c'.high_eq] at w
  have q : Col.Cap (T i+T j) (max i j) :=
    (peak_T i).cap.add (peak_T j).cap (le_max_left _ _) (le_max_right _ _)
  rw [e.recurrence,sub_eq_add_neg] at c'
  have := c'.le ((q.mul b'.cap).add (a'.shift (i+j)).cap.neg
    (le_max_left _ _) (le_max_right _ _))
  omega



theorem Growth.excludes (u : Growth x y x y g p) (e : 12 < p)
    (n : X (square x)≠X (square y)) (z : F2) : X g≠X (square z) := by
  intro t
  have a : X g⁻¹=X (square z)⁻¹ := by
    rw [rho_eq,map_inv,map_inv,map_inv,map_inv,rho_eq.mp t]
  have q : Quadratic g 4 (-2) := by
    rw [Quadratic,t,a]
    exact quadratic_square z
  obtain ⟨_,_,r,w,h⟩ := u
  have := r.ceiling q n
  have := w.ceiling q.inv n.symm
  omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

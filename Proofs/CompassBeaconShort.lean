import Proofs.CompassBeaconFourth

/-! Three consecutive coefficients and the two independent residues at a fourth root. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open Middle
variable {f : R} {h b : ℤ}

theorem bin_special (g : R) :
    bin 0 (Sides.S*g)=bin 2 (Sides.S*g) ∧ bin 1 (Sides.S*g)=bin 3 (Sides.S*g) := by
  induction g using LaurentPolynomial.induction_on' with
  | add x y a t => simp only [mul_add,map_add,a.1,a.2,t.1,t.2]; exact ⟨True.intro,True.intro⟩
  | C_mul_T i a =>
    rw [show LaurentPolynomial.C a*T i=a • (T i:R) by simp [zsmul_eq_mul],
      mul_smul_comm,Sides.S,add_mul,neg_mul,neg_mul,← T_add,← T_add]
    simp only [map_zsmul,map_add,map_neg,bin_T]
    constructor <;> apply congrArg (fun w : ℤ => a • w) <;> split_ifs <;> omega

theorem short_eq (t : TurnDegrees.Ends f h 0) (u : h ≤ 2) :
    f=f.coeff 0 • (T 0:R)+f.coeff 1 • (T 1:R)+f.coeff 2 • (T 2:R) := by
  apply LaurentPolynomial.ext
  intro i
  have p (k : ℤ) : (T k:R).coeff i=if k=i then 1 else 0 := Finsupp.single_apply
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply,p]
  simp only [zsmul_eq_mul]
  by_cases a : i<0 ∨ 2 < i
  · have z : f.coeff i=0 := by
      by_contra v
      have := (extreme_support t).2.2 i (Finsupp.mem_support_iff.mpr v)
      omega
    rw [z]
    split_ifs <;> omega
  have l : 0 ≤ i := by omega
  have w : i≤2 := by omega
  interval_cases i <;> simp



theorem short_cases (t : TurnDegrees.Ends f h 0) (u : h ≤ 2)
    (v : mom 0 f= -1) (p : Sides.S ∣ f-T b) :
    f= -1 ∨ f=T 1 * base := by
  obtain ⟨g,s⟩ := p
  have a := bin_special g
  have l : f.coeff 0≠0 := by
    simpa using Finsupp.mem_support_iff.mp (extreme_support t).2.1
  have e := short_eq t u
  rw [← s,e] at a
  rw [e] at v
  simp only [map_sub,map_add,map_zsmul,bin_T,mom_t,pow_zero] at a v
  norm_num [zsmul_eq_mul] at a v
  have c : (f.coeff 0= -1 ∧ f.coeff 1=0 ∧ f.coeff 2=0) ∨
      (f.coeff 0= -1 ∧ f.coeff 1=1 ∧ f.coeff 2= -1) := by
    split_ifs at a <;> omega
  rw [e]
  rcases c with ⟨q,r,w⟩ | ⟨q,r,w⟩
  · left; simp [q,r,w]
  right
  rw [q,r,w,base,Sides.S,mul_add,mul_add,mul_neg,mul_neg,← T_add,← T_add,
    add_neg_cancel,T_zero]
  simp only [neg_smul,one_smul,mul_one]
  show -1+T 1+ -T 2=T 1+(-T 2+ -1)
  ring
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

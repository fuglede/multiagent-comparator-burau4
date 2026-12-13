import Proofs.CompassMiddleWindow

/-! Only two normalized coefficient lists can occur at width four. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {x : F2} {k : ℤ}

def shape (f : R) (a b c d e : ℤ) := f.coeff 0=a ∧ f.coeff 1=b ∧ f.coeff 2=c ∧
  f.coeff 3=d ∧ f.coeff 4=e

theorem Window.thirds (h : Window (T k*observable x)) :
    let f := T k*observable x
    0 ≤ f.coeff 0+f.coeff 3 ∧ f.coeff 0+f.coeff 3 ≤ 1 ∧
    0 ≤ f.coeff 1+f.coeff 4 ∧ f.coeff 1+f.coeff 4 ≤ 1 := by
  have t := third_binary x k
  dsimp only at t
  rw [h.eq] at t
  simp only [map_add,map_zsmul,third_T] at t
  norm_num only [zsmul_eq_mul,mul_zero,mul_one,zero_add,add_zero,ite_true,ite_false] at t
  exact ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1⟩

def entry (k r : ℤ) : ℤ :=
  (if k%4=r then 1 else 0)+(if (k-1)%4=r then 1 else 0)

theorem Window.fourths (h : Window (T k*observable x)) :
    let f := T k*observable x
    f.coeff 0+f.coeff 4=entry k 0 ∧ f.coeff 1=entry k 1 ∧
    f.coeff 2=entry k 2 ∧ f.coeff 3=entry k 3 := by
  have t (r : ℤ) : bin r (T k*observable x)=entry k r := shifted_bins _ _ _
  have a := t 0
  have b := t 1
  have c := t 2
  have d := t 3
  rw [h.eq] at a b c d
  simp only [map_add,map_zsmul,bin_T] at a b c d
  norm_num only [zsmul_eq_mul,mul_zero,mul_one,zero_add,add_zero,ite_true,ite_false] at a b c d
  exact ⟨a,b,c,d⟩

theorem Window.shapes (h : Window (T k*observable x)) :
    let f := T k*observable x
    (k%4=3 ∧ shape f (-1) 0 1 1 1) ∨ (k%4=2 ∧ shape f 1 1 1 0 (-1)) := by
  have e := h.thirds
  have a := h.fourths
  have u := h.low
  have v := h.top
  dsimp only [shape]
  dsimp only [entry] at a
  have p := Int.emod_nonneg k (by decide : (4:ℤ)≠0)
  have q := Int.emod_lt_of_pos k (by decide : (0:ℤ)<4)
  have c : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  have j : (k-1)%4=(k%4+3)%4 := by omega
  rw [j] at a
  rcases c with t|t|t|t <;> norm_num only [t,ite_true,ite_false] at a <;> omega



theorem width_four (w : width (observable x)=4) :
    ∃ k : ℤ,
      let f := T k*observable x
      Window f ∧ ((k%4=3 ∧ shape f (-1) 0 1 1 1) ∨ (k%4=2 ∧ shape f 1 1 1 0 (-1))) := by
  obtain ⟨k,h⟩ := window_of_width w
  exact ⟨k,h,h.shapes⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle

import Proofs.CompassBalanceScan

/-! A quotient of two readable words in the kernel must be trivial. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open NormalizedReflectionFrame

variable {x y : F2} {i j k l : ℤ}

theorem output_equal (t : rho (foldFree x)=rho (foldFree y)) : output x=output y := by
  have b : rho (foldFree (x*y⁻¹))=1 := by rw [map_mul,map_inv,map_mul,map_inv,t,mul_inv_cancel]
  have e : rho (foldFree (exchange (x*y⁻¹)))=1 :=
    (Nielsen.reword_ker [.swapBasis] _).mpr b
  rw [map_mul,map_inv,map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one,← rho_eq] at e
  simp only [output,Gate.tailCol,e]

theorem Readable.injective (a : Readable x) (b : Readable y)
    (t : rho (foldFree x)=rho (foldFree y)) : x=y := a.decode b (output_equal t)

theorem Lattice.extend (a : Lattice j l x) (s : 3 ∣ i-j) (e : i≠j) (k : ℤ) :
    Readable (generator i k*x) := a.readable.powers i (fun _ => a.extra s e) k

theorem Lattice.injective (a : Lattice i k x) (b : Lattice j l y)
    (t : rho (foldFree x)=rho (foldFree y)) : x=y :=
  a.readable.injective b.readable t

theorem passed_injective {u v : Walk} (a : passed u) (b : passed v)
    (t : rho (foldFree (Y u))=rho (foldFree (Y v))) : Y u=Y v :=
  (readable_of_passed a).injective (readable_of_passed b) t

def NoQuotient (x : F2) := ∀ u v, Readable u → Readable v → x≠u*v⁻¹

theorem no_quotient (n : x≠1) (e : rho (foldFree x)=1) : NoQuotient x := by
  rintro u v a b rfl
  rw [map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one] at e
  exact n (mul_inv_eq_one.mpr (a.injective b e))

theorem NoQuotient.stop (a : NoQuotient x) {u v : Walk} (e : x=Y u*(Y v)⁻¹) :
    passed u=false ∨ passed v=false := by
  by_cases h : passed u
  · right
    exact Bool.eq_false_iff.mpr (fun z => a _ _ (readable_of_passed h) (readable_of_passed z) e)
  exact .inl (Bool.eq_false_iff.mpr h)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance

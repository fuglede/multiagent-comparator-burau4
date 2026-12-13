import Proofs.CompassModesDominance

/-! Re-establish both nonvanishing conditions on entering a pair of levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {q : Modulus} {v : Col} {f g p h k i j a b : ℤ}
variable {n : ℕ}

theorem difference (v : Col) :
    T (-1)*Col.plus v - spread*Col.flat v =
    -(T (-2)*v.y) + ((T (-1)-spread)*v.x + -(T (-1)*spread*v.c)) := by
  simp only [Col.plus,Col.flat,spread,powers]
  linear_combination (v.y+v.c)*Col.unit_T

theorem right_full (y : Col.Peak v.y i) (x : Col.Cap v.x (i-3)) (c : Col.Cap v.c (i-2))
    (l : 4≤n) (d : q.val ∣ (n:ℤ)) : Full q (Col.run n v) := by
  have t := coeff_ne y
  have m : Mark v.y i _ := ⟨y.cap,rfl⟩
  have r : Mark (Col.plus v) (1+i) (v.y.coeff i) := by
    rw [Col.plus,add_comm v.x]
    exact smaller (smaller (m.shift 1) x (by omega)) (long_mark.cap.mul c) (by omega)
  have s : Mark (Col.flat v) i (v.y.coeff i) := by
    rw [Col.flat,add_comm v.x]
    exact smaller (smaller m x (by omega)) (slope_mark.cap.mul c) (by omega)
  refine ⟨_,_,_,_,right_frame y (x.mono (by omega)) (c.mono (by omega)) l,by omega,
    .inr (.inr ⟨by rwa [show (n:ℤ)+(1+i)-i-1=n by omega],right_sep r s t n ?_⟩)⟩
  rw [difference]
  have z : Col.Cap (T (-1)-spread) 0 := by
    rw [sub_eq_add_neg]
    exact (peak_T (-1)).cap.add spread_mark.cap.neg (by decide) le_rfl
  refine ⟨-2+i,(y.shift (-2)).neg.add ?_ (i:=i-3) (by omega),by omega⟩
  exact (z.mul x).add ((spread_mark.cap.shift (-1)).mul c).neg (by omega) (by omega)

theorem initial (l : 4≤n) (d : q.val ∣ (n:ℤ)) : Full q (Col.run n Gate.origin) := by
  have p : Mark (Col.plus Gate.origin) (1+0) 1 := by
    simpa [Col.plus,Gate.origin] using long_mark
  have q : Mark (Col.flat Gate.origin) 0 1 := by
    simpa [Col.flat,Gate.origin,slope] using slope_mark
  have r : Col.Cap (Col.minus Gate.origin) (0+1) := by
    apply minus_bound
    · exact cap_zero _
    · exact cap_zero _
    exact peak_one.cap.mono (by decide)
  refine ⟨_,_,_,_,create p q r (by decide) (by decide) l,by omega,
    .inr (.inr ⟨by rwa [show (n:ℤ)+(1+0)-0-1=n by omega],right_sep p q (by decide) n ?_⟩)⟩
  rw [difference]
  simp only [Gate.origin,mul_zero,neg_zero,mul_one,zero_add]
  exact ⟨_,((spread_mark.peak (by decide)).shift (-1)).neg,by decide⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes

import Proofs.CompassPoleCharge

/-! Opposite reflected powers can survive the phase test only at multiples of three. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem reflected_three {i k : ℤ} {u : F2} (hi : 2 ≤ i%6) (hu : u ∈ H)
    (a : accepts (vec (generator i k*u*generator (1-i) (-k)))) : k%3=0 := by
  have t : Spells [(i,k),(1-i,-k)] (generator i k*u*generator (1-i) (-k)) := by
    simpa only [mul_one] using Spells.step i k hu (.step (1-i) (-k) H.one_mem .start)
  have f := charge_zero t a
  simp only [charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,shift,rate,
    weight3] at f
  rw [show (1-i)%2 = 1-i%2 by omega] at f
  rcases (crossing i).tag with e|e <;> rw [e] at f <;> split_ifs at f <;> omega

theorem charge_walk (w : Walk) (a : accepts (vec (Y w))) : charge (w.map fun p =>
    (p.1,sign p.2)) % 6 = 0 := by
  refine charge_zero ?_ a
  clear a
  induction w with
  | nil =>
    rw [show Y []=1 from map_one exchange]
    exact .start
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    rw [Y_cons]
    simpa only [List.map_cons,mul_one] using Spells.step i (sign d) H.one_mem ih

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole

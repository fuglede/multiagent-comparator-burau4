import Proofs.CompassSignalDivisor

/-! The signed label polynomial and its two remainders. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

def signal : Walk → R
  | [] => 0
  | (i,true)::l => (i : R) + T 1 * signal l
  | (i,false)::l => T (-1) * (signal l - (i : R))

def jetPart (s : Counts) : R :=
  (s.a : R) + s.b*delta + s.c*delta^2 + s.d*delta^3

def cubePart (s : Counts) : R := (s.x : R) + (s.y : R) + (s.x : R) * T 1

def Accurate (f : R) (s : Counts) : Prop :=
  delta^4 ∣ f - jetPart s ∧ cyclo ∣ f - cubePart s

theorem jet_step (i : ℤ) (s : Counts) :
    (i : R) + T 1 * jetPart s - jetPart (up i s) = delta^4 * (s.d : R) := by
  simp only [jetPart,delta,up,Int.cast_add]
  ring

theorem cube_step (i : ℤ) (s : Counts) :
    (i : R) + T 1 * cubePart s - cubePart (up i s) = cyclo * (s.x : R) := by
  simp only [cubePart,cyclo,up,Int.cast_sub]
  ring

private theorem next_iff (i : ℤ) (f m a b c : R) (he : (i : R) + T 1*a-b = m*c) :
    m ∣ (i : R) + T 1*f - b ↔ m ∣ f - a := by
  have ht : T (-1) * T 1 = (1 : R) := by rw [← T_add]; exact T_zero
  have he' : (i : R) + T 1*f - b = T 1 * (f-a) + m*c := by rw [← he]; ring
  rw [he']
  constructor
  · intro h
    have hu := dvd_sub h (dvd_mul_right m c)
    rw [add_sub_cancel_right] at hu
    simpa only [← mul_assoc,ht,one_mul] using dvd_mul_of_dvd_right hu (T (-1) : R)
  · intro h
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right _ _)

theorem accurate_iff (i : ℤ) (f : R) (s : Counts) :
    Accurate ((i : R) + T 1 * f) (up i s) ↔ Accurate f s := by
  rw [Accurate,Accurate,next_iff _ _ _ _ _ _ (jet_step i s),next_iff _ _ _ _ _ _ (cube_step i s)]

theorem accurate (w : Walk) : Accurate (signal w) (count w) := by
  induction w with
  | nil => simp [signal,count,Accurate,cubePart,jetPart,start]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · apply (accurate_iff i _ _).mp
      have ht : T 1 * T (-1) = (1 : R) := by rw [← T_add]; exact T_zero
      rwa [signal,← mul_assoc,ht,one_mul,add_sub_cancel,count,up_down]
    · rw [signal,count,accurate_iff]; exact ih

theorem mask_difference {u v : Walk} (h : count u = count v) :
    mask ∣ signal u - signal v := by
  obtain ⟨a,b⟩ := accurate u
  rw [h] at a b
  refine mask_dvd ?_ ?_
  · simpa only [sub_sub_sub_cancel_right] using dvd_sub a (accurate v).1
  · simpa only [sub_sub_sub_cancel_right] using dvd_sub b (accurate v).2

theorem mask_identity {w : Walk} (h : run w = 1) : mask ∣ signal w := by
  simpa only [signal,sub_zero] using mask_difference (v := []) (closed h).2

end
end Burau4.Compass.Signal

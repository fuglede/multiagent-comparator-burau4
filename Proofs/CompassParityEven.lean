import Proofs.CompassParityCount

/-! Cyclic parity defects occur in pairs on any kernel word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame Flank

def index : F2 →* Multiplicative ℤ :=
  FreeGroup.lift fun b : Bool => Multiplicative.ofAdd (if b then 0 else 1)

theorem index_parity (w : Walk) : 2 ∣ (w.length : ℤ) - (index (Y w)).toAdd := by
  induction w with
  | nil => simp [Y,plain]
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    have e : (index (generator i (sign d))).toAdd = sign d := by
      simp [index,generator,axisGen,crossGen]
    rw [Y_cons,map_mul,show (index (generator i (sign d)) * index (Y w)).toAdd =
      (index (generator i (sign d))).toAdd + (index (Y w)).toAdd from rfl,
      e,List.length_cons,Nat.cast_succ]
    cases d <;> simp [sign] <;> omega

theorem length_even {w : Walk} (h : Kernel w) : 2 ∣ (w.length : ℤ) := by
  have g : ⁅EvenFold.even,EvenFold.even⁆ ≤ index.ker := by
    refine Subgroup.commutator_le.mpr fun x _ y _ => MonoidHom.mem_ker.mpr ?_
    rw [map_commutatorElement]
    exact (Commute.all _ _).commutator_eq
  have f := MonoidHom.mem_ker.mp (g (EvenFold.mem_commutator_even_of_rho_eq_one (kernel_eq h)))
  simpa [f] using index_parity w

def color (t : ℤ) (p : Letter) := if 2 ∣ t ∧ p.2 then p.1+1 else p.1

theorem cost_parity (t : ℤ) (p q : Letter) :
    2 ∣ (cost t p q : ℤ) - t + color t p - color t q := by
  obtain ⟨i,b⟩ := p
  obtain ⟨j,d⟩ := q
  cases b <;> cases d <;> simp [cost,color] <;> split_ifs <;> omega

theorem telescoping (t : ℤ) (p q : Letter) (w : Walk) :
    2 ∣ (faults t p (w++[q]) : ℤ) - t*((w.length : ℤ)+1) + color t p - color t q := by
  induction w generalizing p with
  | nil => simpa [faults] using cost_parity t p q
  | cons r w ih =>
    rw [List.cons_append,faults,List.length_cons,Nat.cast_succ,Nat.cast_add,mul_add t _ 1,mul_one]
    have := cost_parity t p r
    have := ih r
    omega

theorem four {w : Walk} (h : Kernel w) (t : ℤ) : 4≤cyclic t w := by
  have a := three h t
  have b := dvd_mul_of_dvd_right (length_even h) t
  cases w with
  | nil => simp [cyclic] at a
  | cons p w =>
    have u := telescoping t p p w
    rw [List.length_cons,Nat.cast_succ] at b
    rw [cyclic] at a ⊢
    omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

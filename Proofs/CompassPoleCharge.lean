import Proofs.CompassPoleDigitPower

/-! An additive necessary congruence unaffected by arbitrary vertex fillers. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem sixth_sep {n : ℤ} (h : (4:Eis) ∣ 1 - mult n) : n%6=0 := by
  have a : residues 4 (1-mult n) := (residues_iff _ _).mpr (by simpa using h)
  rw [mult_residue] at a
  by_contra ht
  rcases (by omega : n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5) with e|e|e|e|e <;>
    rw [e] at a <;> exact absurd a (by unfold residues; decide)

theorem Phase.test {x : F2} {m n : ℤ} (t : Tag x m) (p : Phase (Z x m) n)
    (a : accepts (vec x)) : n%6=0 := by
  have h := p.corner
  rw [t.corner a] at h
  exact sixth_sep h

def charge (l : Powers) := (l.map (fun p => shift p.1 p.2)).sum

theorem neutral_phase : Phase (Z 1 0) 0 := by
  rw [plain_one]
  constructor <;> simp [mult_zero]

theorem Spells.phase {l : Powers} {x : F2} (h : Spells l x) :
    ∃ m : ℤ, Tag x m ∧ Phase (Z x m) (charge l) := by
  induction h with
  | start => exact ⟨0,⟨reads_one.base,reads_one.top⟩,neutral_phase⟩
  | @step l x u i k hu _ ih =>
    obtain ⟨m,t,f⟩ := ih
    obtain ⟨n,e⟩ := scalar (vertex_of_mem hu)
    refine ⟨_,((tag_gen i k).mul (tag_vertex hu e)).mul t,?_⟩
    rw [Z_mul,Z_mul]
    simpa only [add_zero,charge,List.map_cons,List.sum_cons] using
      ((phase_gen i k).mul (phase_vertex hu e)).mul f

theorem charge_zero {l : Powers} {x : F2} (h : Spells l x) (a : accepts (vec x)) :
    charge l % 6 = 0 := by
  obtain ⟨_,t,p⟩ := h.phase
  exact p.test t a

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole

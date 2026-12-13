import Proofs.CompassNinePhase

/-! The entire first-jet condition for a square is a finite
condition on the residues and a system of linear equations. -/
namespace Burau4.Compass.Nine
noncomputable section

def baseTest (r : List Bool) :=
  ∀ i : I, finish (finish i r) r = i ∧ mulPhase i (r++r) = want r

def linearTest (l : Runs) :=
  baseTest (residues l) ∧ ∀ i, 18*paired i l = target i (residues l)

theorem doubled (l : Runs) (i : I) :
    let w := writeRuns l
    let r := residues l
    finish i (w++w) = finish (finish i r) r ∧
    mulPhase i (w++w) = mulPhase i (r++r) ∧
    weight i (w++w) = weight i (r++r) + 18*paired i l := by
  dsimp only
  simp only [paired,(scan_append _ _ _).1,phase_append,weight_append,phase_residue,
    (decompose _ _).1,(decompose _ _).2]
  exact ⟨trivial,trivial,by ring⟩

variable {l : Runs}

theorem fee_iff (hc : Closed (writeRuns l))
    (hm : moment (writeRuns l) = (high (writeRuns l) : ℤ)+1)
    (i : I) (hs : finish (finish i (residues l)) (residues l) = i) :
    fee i (writeRuns l ++ writeRuns l) = 4*((high (writeRuns l)*2 : ℕ) : ℤ) ↔
      18*paired i l = target i (residues l) := by
  have he := fee_weight i (writeRuns l ++ writeRuns l)
  have ho : offset (writeRuns l) = offset (residues l) := offset_residues l []
  rw [(doubled l i).1,hs,(doubled l i).2.2,List.count_append,List.count_append] at he
  rw [target,← ho,offset,hm]
  have := counts (writeRuns l)
  unfold Closed at hc
  unfold high
  omega

theorem linear_iff (hc : Closed (writeRuns l))
    (hm : moment (writeRuns l) = (high (writeRuns l) : ℤ)+1) :
    linearTest l ↔ scalarJet (writeRuns l ++ writeRuns l) (high (writeRuns l)*2) := by
  rw [exact_iff]
  constructor
  · rintro ⟨hb,ha⟩ i
    rw [(doubled l i).1,(doubled l i).2.1,phase_goal hm,fee_iff hc hm i (hb i).1]
    exact ⟨(hb i).1,(hb i).2,ha i⟩
  · intro h
    have hu (i : I) := h i
    simp only [(doubled l _).1,(doubled l _).2.1,phase_goal hm] at hu
    exact ⟨fun i => ⟨(hu i).1,(hu i).2.1⟩,
      fun i => (fee_iff hc hm i (hu i).1).mp (hu i).2.2⟩

theorem linear_of_square (h : Square (writeRuns l)) : linearTest l := by
  have hm := Square.moment_eq (n := 0) (r := writeRuns l) h
  have he : pencil (writeRuns l ++ writeRuns l) = scalar (high (writeRuns l)*2) := by
    rw [pencil_append,← pow_two,h.eq]
  exact (linear_iff h.closed (by simpa using hm)).mpr (by simp [scalarJet,valueM,derivM,he])

end
end Burau4.Compass.Nine

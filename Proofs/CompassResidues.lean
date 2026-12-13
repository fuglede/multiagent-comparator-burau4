import Proofs.CompassProgression

/-! The run residues determine the full directional imbalance
of a square. Thus progression steps add equal amounts of P and Q. -/
namespace Burau4.Compass
noncomputable section

def offset (w : List Bool) := moment w - w.count false

def residues (l : Runs) := writeRuns (l.map fun p => (p.1,p.2%6))

theorem offset_six (a b : List Bool) (d : Bool) (k : ℕ) :
    offset (a ++ (List.replicate (6*k) d ++ b)) = offset (a++b) := by
  cases d
  · have hh : moment (a ++ (List.replicate (6*k) false ++ b)) = moment (a++b) + 6*k :=
      cross_moment a b 0 k
    unfold offset
    rw [hh]
    simp
    omega
  · unfold offset
    rw [show moment (a ++ (List.replicate (6*k) true ++ b)) = moment (a++b) from
      moment_insert a b k]
    simp [List.count_replicate]

theorem offset_residues (l : Runs) (a : List Bool) :
    offset (a ++ writeRuns l) = offset (a ++ residues l) := by
  induction l generalizing a with
  | nil => rfl
  | cons p l ih =>
    rw [write_cons,show residues (p::l) = List.replicate (p.2%6) p.1 ++ residues l from rfl]
    have he : List.replicate p.2 p.1 =
        List.replicate (6*(p.2/6)) p.1 ++ List.replicate (p.2%6) p.1 := by
      rw [List.replicate_append_replicate,Nat.div_add_mod]
    rw [he,List.append_assoc,offset_six,← List.append_assoc,← List.append_assoc,ih]

theorem Square.imbalance {l : Runs} (h : Square (writeRuns l)) :
    let w := writeRuns l
    2*((w.count true : ℤ)-w.count false) = 3*(offset (residues l)-1) := by
  have he : offset (writeRuns l) = offset (residues l) := offset_residues l []
  have hm := Square.moment_gap (r := writeRuns l) (n := 0) h
  have := counts (writeRuns l)
  dsimp only
  rw [← he,offset]
  omega

theorem Square.residue_identity {l : Runs} (h : Square (writeRuns l)) :
    let w := writeRuns l
    let r := residues l
    let q := (r.count false : ℤ)
    2*((w.count true : ℤ)-w.count false) + 6*q + spread r + 12*badPairs r = 2*q^2 := by
  have he := deficit_eq (residues l)
  have hi := h.imbalance
  unfold deficit at he
  unfold offset at hi
  dsimp only at *
  linarith

theorem residues_grow (N i j k : ℕ) (l : Runs) :
    residues (grow N i j k l) = residues l := by
  simp [residues,grow,List.map_map,Function.comp_def,mul_left_comm k 6]

theorem Square.equal_growth {l : Runs} (h : Square (writeRuns l)) {N i j k : ℕ}
    (hg : Square (writeRuns (grow N i j k l))) :
    let w := writeRuns l
    let r := writeRuns (grow N i j k l)
    r.count true + w.count false = r.count false + w.count true := by
  have he := hg.imbalance
  have hi := h.imbalance
  dsimp only at *
  rw [residues_grow] at he
  omega

end
end Burau4.Compass

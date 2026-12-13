import Proofs.CompassNineResidues

/-! The run residues determine all nine signed totals on the
doubled word. The right sides can be checked before lifting any run. -/
namespace Burau4.Compass.Nine
noncomputable section

def target (i : I) (r : List Bool) := 1 - offset r - weight i (r++r)
def paired (i : I) (l : Runs) := net (finish i (residues l)) l + net i l

def admissible (r : List Bool) :=
  ∀ i : I, finish (finish i r) r = i ∧ 18 ∣ target i r ∧
    (finish i r = i → 36 ∣ target i r)

theorem weight_square {w : List Bool} (h : Square w) (i : I) :
    weight i (w++w) = 1 - offset w := by
  have he := (square_test h i).2
  have hm := Square.moment_gap (n := 0) (r := w) h
  have := counts w
  unfold loads at he
  rw [weight,offset,List.count_append]
  omega

variable {l m : Runs}

theorem allocation (h : Square (writeRuns l)) (i : I) :
    18 * paired i l = target i (residues l) := by
  have he := weight_square h i
  have hu : offset (writeRuns l) = offset (residues l) := offset_residues l []
  rw [hu,weight_append,(decompose i l).1,(decompose _ _).2,(decompose i l).2] at he
  rw [paired,target,weight_append]
  omega

theorem admissible_of_square (h : Square (writeRuns l)) : admissible (residues l) := by
  intro i
  have he := (square_test h i).1
  simp only [(decompose _ _).1] at he
  refine ⟨he,⟨paired i l,(allocation h i).symm⟩,?_⟩
  intro hf
  refine ⟨net i l,?_⟩
  rw [← allocation h,paired,hf]
  ring

theorem determined (h : Square (writeRuns l)) (k : Square (writeRuns m))
    (hr : residues l = residues m) (i : I) : paired i l = paired i m := by
  have := allocation h i
  rw [hr,← allocation k] at this
  omega

theorem constant_on_ray {a b n t : ℕ} (h : Square (writeRuns l))
    (k : Square (writeRuns (grow n a b t l))) (i : I) :
    paired i (grow n a b t l) = paired i l :=
  determined k h (residues_grow _ _ _ _ _) i

end
end Burau4.Compass.Nine

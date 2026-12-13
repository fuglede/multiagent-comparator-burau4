import Proofs.CompassNineSquare

/-! Subtract the uniform contribution. A block of six equal letters
now changes just one of the nine coordinates. -/
namespace Burau4.Compass.Nine
noncomputable section

def weight (i : I) (w : List Bool) : ℤ := fees i w - 3*hits i w - w.count false

theorem weight_append (i : I) (l r : List Bool) :
    weight i (l++r) = weight (finish i r) l + weight i r := by
  simp only [weight,(scan_append _ _ _).2.1,(scan_append _ _ _).2.2,List.count_append]
  omega

def point (d : Bool) : I := if d then 0 else 8

def sign (d : Bool) : ℤ := if d then -1 else 1

def contribution (i : I) (d : Bool) : ℤ := if i = point d then sign d else 0

theorem six (i : I) (d : Bool) :
    finish i (List.replicate 6 d) = i ∧
    weight i (List.replicate 6 d) = 18 * contribution i d := by
  cases d <;> fin_cases i <;> decide

theorem many (i : I) (d : Bool) (k : ℕ) :
    finish i (List.replicate (6*k) d) = i ∧
    weight i (List.replicate (6*k) d) = 18 * (contribution i d * k) := by
  induction k with
  | zero => simp [finish,weight,fees,hits]
  | succ k ih =>
    rw [Nat.mul_succ,← List.replicate_append_replicate,(scan_append _ _ _).1,weight_append,
      (six i d).1,(six i d).2,ih.1,ih.2]
    push_cast
    exact ⟨rfl,by ring⟩

def net (i : I) : Runs → ℤ
  | [] => 0
  | p :: l => contribution (finish i (residues l)) p.1 * (p.2/6 : ℕ) + net i l

theorem run_point (i : I) (d : Bool) (n : ℕ) :
    contribution (finish i (List.replicate n d)) d = contribution i d := by
  have he (j : I) : contribution (move d j) d = contribution j d := by
    cases d <;> revert j <;> decide
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,finish,he,ih]

theorem decompose (i : I) (l : Runs) :
    finish i (writeRuns l) = finish i (residues l) ∧
    weight i (writeRuns l) = weight i (residues l) + 18*net i l := by
  induction l with
  | nil => simp [writeRuns,residues,net]
  | cons p l ih =>
    have he : List.replicate p.2 p.1 =
        List.replicate (6*(p.2/6)) p.1 ++ List.replicate (p.2%6) p.1 := by
      rw [List.replicate_append_replicate,Nat.div_add_mod]
    rw [write_cons,show residues (p::l) = List.replicate (p.2%6) p.1 ++ residues l from rfl,he,net]
    simp only [(scan_append _ _ _).1,weight_append,(many _ _ _).1,(many _ _ _).2,
      ih.1,ih.2,run_point]
    exact ⟨trivial,by ring⟩

end
end Burau4.Compass.Nine

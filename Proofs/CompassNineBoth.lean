import Proofs.CompassNineSignScan

/-! The odd examples survive both first-order tests at once. -/
namespace Burau4.Compass.Nine
noncomputable section

theorem evolves_sample : evolves (fun k => pencil (writeRuns (sample k))) := by
  let l := writeRuns [(true,5),(false,3),(true,3)]
  let r := writeRuns ((false,9)::tailRuns)
  have he (k : ℕ) : writeRuns (sample k) =
      List.replicate (6*k) true ++ (l ++ (List.replicate (6*k) false ++ r)) := by
    simp only [sample,l,r,write_cons,show writeRuns [] = [] from rfl,List.append_nil,
      List.append_assoc,show 5+6*k = 6*k+5 by omega,show 9+6*k = 6*k+9 by omega,
      ← List.replicate_append_replicate]
  simp only [he,pencil_append]
  exact (evolves_six true).mul ((constant _).mul ((evolves_six false).mul (constant _)))

theorem evolves_scalar : evolves (fun k => scalar ((18+6*k)*2)) := by
  intro k
  simp only [(sign_scalar _).1,(sign_scalar _).2,← sub_smul]
  push_cast
  constructor
  · trivial
  · congr 1
    ring

theorem sample_high (k : ℕ) : high (writeRuns (sample k)) = 18+6*k := by
  rw [high,sample_size]
  have he : (writeRuns (sample k)).count true = 15 + 6*k := by
    simp only [sample,write_cons,List.count_append,List.count_replicate,
      show (writeRuns tailRuns).count true = 7 by decide]
    simp
    omega
  rw [he]
  omega

theorem both_tests (k : ℕ) :
    let w := writeRuns (sample k)
    w.length = 39 + 12*k ∧ joint w ∧
    same (pencil w ^ 2) (scalar (high w * 2)) ∧ pencil w ^ 2 ≠ scalar (high w * 2) := by
  obtain ⟨hl,hj,hn⟩ := limitation k
  refine ⟨hl,hj,?_,hn⟩
  rw [sample_high]
  have hu : evolves (fun k => pencil (writeRuns (sample k)) ^ 2) := by
    simp only [pow_two]
    exact evolves_sample.mul evolves_sample
  exact interpolate hu evolves_scalar (signed_sample_small 0 (.inl rfl))
    (signed_sample_small 1 (.inr rfl)) k

end
end Burau4.Compass.Nine

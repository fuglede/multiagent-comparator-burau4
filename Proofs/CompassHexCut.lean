import Proofs.CompassHexPath

/-! Remove two opposite directions. A balanced path stays balanced,
and each removal accounts for enough forward jumps. -/
namespace Burau4.Compass.Hex
open scoped Fin.CommRing
noncomputable section

def Balanced (w : Path) :=
  h w 0 - h w 3 = h w 2 - h w 5 ∧ h w 0 - h w 3 = h w 4 - h w 1

def score (w : Path) : ℤ :=
  let x := h w 0 + h w 3
  let y := h w 1 + h w 4
  let z := h w 2 + h w 5
  x*y + y*z + z*x + (h w 0 - h w 3)^2

def HasPair (w : Path) := ∃ i : Fin 6, i ∈ w ∧ i+3 ∈ w

theorem opp (i : Fin 6) : i+3+3 = i := by revert i; decide

theorem cut {w : Path} (h : HasPair w) :
    ∃ (i : Fin 6) (l p r : Path), w = l ++ i :: (p ++ (i+3)::r) := by
  obtain ⟨i,hi,hj⟩ := h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hi
  rcases List.mem_append.mp hj with h|h
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem h
    exact ⟨i+3,a,b,r,by simp [opp]⟩
  · have hh : i+3 ≠ i := by exact (by decide : ∀ j : Fin 6, j+3 ≠ j) i
    obtain ⟨p,t,rfl⟩ := List.append_of_mem ((List.mem_cons.mp h).resolve_left hh)
    exact ⟨i,l,p,t,rfl⟩

theorem cut_bad (i : Fin 6) (l p r : Path) :
    bad (l ++ (p++r)) + ahead i (l ++ (p++r)) ≤ bad (l ++ i :: (p ++ (i+3)::r)) := by
  rw [bad_insert,← List.append_assoc l p ((i+3)::r),bad_insert,opp,List.append_assoc l p]
  simp only [ahead,h_append,h_cons]
  unfold h
  omega

theorem cut_score {i : Fin 6} {l p r : Path}
    (hb : Balanced (l ++ i :: (p ++ (i+3)::r))) :
    Balanced (l ++ (p++r)) ∧
    score (l ++ i :: (p ++ (i+3)::r)) = score (l ++ (p++r)) + 4*ahead i (l ++ (p++r)) := by
  let w := l ++ i :: (p ++ (i+3)::r)
  let t := l ++ (p++r)
  have he (j : Fin 6) : h w j = h t j + (if i=j then 1 else 0) +
      (if i+3=j then 1 else 0) := by
    simp only [w,t,h_append,h_cons]
    ring
  change Balanced w at hb
  change Balanced t ∧ score w = score t + 4*ahead i t
  unfold Balanced score ahead at *
  simp only [he] at hb ⊢
  fin_cases i <;> norm_num at hb ⊢ <;> constructor <;> first | omega | linarith

end
end Burau4.Compass.Hex

import Proofs.CompassIncidenceCompare

/-! For a reflected pair the integer slope is prescribed, including its sign. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


open Seven

theorem reflected_slope {i k d : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hk : k ≠ 0)
    (h : Local (vec (generator i k*generator (1-i) (-k))) d) : 4*d = 11*k-2 := by
  let x := generator i k*generator (1-i) (-k)
  let s := bridge i (1-i) k (-k) 0 0
  have e : Correct x s := by
    have hu : Correct 1 (innerStats 0 0) := correct_one
    simpa only [s,bridge,x,mul_one] using (((correct_gen i k).mul hu).mul (correct_gen (1-i) (-k)))
  have hp : s.p = 0 := by
    simp only [s,bridge,combine,entry,innerStats,penalty]; ring
  have hz : mom 0 (X x 1 0) = 0 := congrArg (fun A : Mat => A 1 0) e.unit
  have hq := h.second hz
  rw [vec,map_add] at hq
  change rowSum (Q x) 0 = 2*d*D x 1 0 at hq
  rw [e.quad,e.mid,hp] at hq
  unfold s at hq
  rw [(reflected i k 0 0).1,(reflected i k 0 0).2,obstruction] at hq
  have hn : 2*k*penalty i*(2*i-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hk) (mul_ne_zero hi (sub_ne_zero.mpr ho)))
      (by omega)
  apply mul_left_cancel₀ hn
  linear_combination hq

namespace Col

theorem incompatible {n : ℕ} {k : ℤ} (hn : 0 < n) (hk : k % 4 = 2)
    (hs : ∀ d, Local (finish n k).pair d → 4*d = 11*k-2) :
    ¬ Reach (finish n k).pair := by
  intro e
  have hd := dual_finish n k
  rcases lt_or_ge k 0 with h|h
  · by_cases he : k = -2
    · subst k
      obtain ⟨c,y⟩ := tie hn
      have a : Gap (finish n (-2)) 0 := ⟨_,c,y.cap.mono (by omega)⟩
      have b : Gap (finish n (-2)).dual (-1) := by
        rw [hd,neg_neg]; exact up_finish hn le_rfl
      have h := hs _ ((a.test b e).2 rfl)
      simp only [offset,pair,y.high_eq,c.high_eq] at h
      omega
    obtain ⟨i,j,a,b,t⟩ := large hn (by omega : 3 ≤ -k)
    rw [neg_neg] at b
    exact (not_le_of_gt t) (by have := (b.test (hd.symm ▸ a) e).1; omega)
  · by_cases he : k = 2
    · subst k
      obtain ⟨c,y⟩ := tie hn
      have a : Gap (finish n 2) (-1) := up_finish hn le_rfl
      have b : Gap (finish n 2).dual 0 := by
        rw [hd]; exact ⟨_,c,y.cap.mono (by omega)⟩
      have t := hs _ ((a.test b e).2 rfl)
      have u := a.offset_le (fun h => y.ne (by rw [← hd]; simp [dual,h]))
      omega
    obtain ⟨i,j,a,b,t⟩ := large hn (by omega : 3 ≤ k)
    exact (not_le_of_gt t) (a.test (hd.symm ▸ b) e).1

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence

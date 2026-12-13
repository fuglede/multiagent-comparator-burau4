import Proofs.CompassIncidenceRecover

/-! The exceptional switch has a tied endpoint, uniformly in the length of the run. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

theorem factors_two : Peak ((1+T 1)*(T 1+T (-1))) 2 ∧ Peak (-(T 1*P)) 2 :=
  ⟨((peak_T 1).after peak_one.cap (by decide)).mul
    ((peak_T 1).add (peak_T (-1)).cap (by decide)),
    ((peak_T 1).mul (show Peak P 1 from ends_reflection.2.2.2.hi)).neg⟩

theorem change_caps {v : Col} {h : ℤ} (a : State v h) :
    Cap (flat (change (-2) v)) (h+1) ∧ Cap (minus (change (-2) v)) (h+1) := by
  have r : Peak (1+T (-1)) 0 := peak_one.add (peak_T (-1)).cap (by decide)
  have s : Peak (T (-1)*(T 1+T (-1))) 0 :=
    (peak_T (-1)).mul ((peak_T 1).add (peak_T (-1)).cap (by decide))
  have b := a.y.shift 2
  have d := (a.x.shift (-2)).cap
  simp only [flat,minus,change,neg_neg]
  exact ⟨(b.add d (j := h+1) (by omega) (by omega)).add (r.mul a.c).cap le_rfl (by omega),
    (b.add (d.shift (-1)) (j := h+1) (by omega) (by omega)).add
      (s.mul a.c).cap le_rfl (by omega)⟩

theorem change_flat {v : Col} {h : ℤ} (a : Regular v h) :
    Peak (flat (change (-2) v)) (h+1) := by
  have r : Peak (1+T (-1)) 0 := peak_one.add (peak_T (-1)).cap (by decide)
  simp only [flat,change,neg_neg,show h+1 = 2+(h-1) by omega]
  exact ((a.exact_y.shift 2).add (a.x.shift (-2)).cap (by omega)).add (r.mul a.c).cap (by omega)

theorem switch_peak (n : ℕ) : Peak (plus (change (-2) (run n seed))) 2 := by
  rw [plus_change,flat_run,minus_run,show flat seed = 1 by simp [flat,seed],
    show minus seed = T (-1) by simp [minus,seed],mul_one]
  obtain ⟨a,b⟩ := factors_two
  exact a.add (b.mul ((peak_T (-1)).shift (-(n:ℤ)))).cap (by omega)

theorem stage_bounds {n : ℕ} (hn : 0 < n) :
    Regular (stage n (-2)) (2*n+2) ∧ Cap (flat (stage n (-2))) ((n:ℤ)+1) ∧
    Cap (minus (stage n (-2))) (-(n:ℤ)) := by
  obtain ⟨w,b⟩ := change_caps (initial hn)
  have e : Cap (flat (stage n (-2))) ((n:ℤ)+1) := by rwa [stage,flat_run]
  have f : Cap (minus (stage n (-2))) (-(n:ℤ)) := by
    rw [stage,minus_run]
    exact (b.shift _).mono (by push_cast; omega)
  refine ⟨recover_regular ?_ (e.mono (by omega)) (f.mono (by omega)),e,f⟩
  rw [stage,plus_run]
  convert (switch_peak n).shift ((↑(2*n+1:ℕ)):ℤ) using 1
  push_cast; omega

theorem tie {n : ℕ} (hn : 0 < n) :
    Peak (finish n (-2)).c (2*n+3) ∧ Peak (finish n (-2)).y (2*n+3) := by
  obtain ⟨a,w,b⟩ := stage_bounds hn
  obtain ⟨r,s⟩ := factors_two
  apply recover_tie
  · rw [finish,plus_run,plus_change]
    exact (((r.cap.mul w).add (s.cap.mul b) (j := (n:ℤ)+3) (by omega) (by omega)).shift _).mono
      (by omega)
  · rw [finish,flat_run]; exact change_flat a
  · rw [finish,minus_run]
    exact ((change_caps a.toState).2.shift _).mono (by omega)

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence

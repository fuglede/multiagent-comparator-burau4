import Proofs.CompassVisits

/-! The distance from equality in the dispersion estimate is
a nonnegative multiple of twelve in the doubled inequality. -/
namespace Burau4.Compass
open ReflectionWords
noncomputable section

theorem coord_mod (r : List Bool) :
    let (x,y,z) := misses r
    let q := (r.count false : ℤ)
    4 ∣ coord r 0 - 1 + 2*(q-x) ∧
    4 ∣ coord r 1 + 1 + 2*(q-y) ∧
    4 ∣ coord r 2 - 1 + 2*(q-z) := by
  induction r with
  | nil => norm_num [misses,coord,show pencil [] = 1 from rfl,projector]
  | cons d r ih =>
    rw [misses]
    generalize misses r = v at *
    obtain ⟨x,y,z⟩ := v
    dsimp only at ih
    cases d
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_q r) |>.imp_right Prod.mk.inj
      simp [ha,hb,hc]
      omega
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_p r) |>.imp_right Prod.mk.inj
      simp [ha,hb,hc]
      omega

def deficit (r : List Bool) : ℤ :=
  let q := (r.count false : ℤ)
  3 - 3*q + 2*q^2 - 3*moment r - spread r

theorem deficit_p (r : List Bool) : deficit (true::r) = deficit r := by
  unfold deficit spread
  rw [misses]
  generalize misses r = v
  obtain ⟨x,y,z⟩ := v
  simp [moment_p]
  ring

theorem deficit_q (r : List Bool) :
    deficit (false::r) = deficit r +
      3 * (coord r 2 - 1 + 2*((r.count false : ℤ) - (misses r).2.2)) := by
  have he := (misses_spec r).1
  unfold deficit spread
  rw [misses]
  generalize misses r = v at *
  obtain ⟨x,y,z⟩ := v
  dsimp only at he
  simp [moment_q]
  linear_combination 2 * he

theorem deficit_dvd (r : List Bool) : 12 ∣ deficit r := by
  induction r with
  | nil =>
    have he := congrArg (fun s => s.2.2.2) (scanMoment_spec [])
    simp [scanMoment] at he
    norm_num [deficit,spread,misses,← he]
  | cons d r ih =>
    cases d
    · rw [deficit_q]
      exact dvd_add ih (mul_dvd_mul_left 3 (coord_mod r).2.2)
    · rwa [deficit_p]

theorem Square.visits_exact {r : List Bool} (h : Square r) (i : Color) :
    ∃ k : ℕ, 2*(r.length : ℤ) + 2*r.count false + dispersion i r + 12*k =
      2*(r.count false : ℤ)^2 := by
  obtain ⟨k,hk⟩ := deficit_dvd r
  have hh := moment_spread r
  dsimp only at hh
  unfold deficit at hk
  dsimp only at hk
  have hn : 0 ≤ k := by linarith
  refine ⟨k.toNat,?_⟩
  rw [Int.toNat_of_nonneg hn,← spread_eq i h.closed]
  have he := Square.moment_gap (r := r) (n := 0) h
  have hc : (r.count false : ℤ) + r.count true = r.length := by exact_mod_cast counts r
  rw [Nat.cast_zero] at he
  linear_combination he - hk - hc

end
end Burau4.Compass

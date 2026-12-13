import Proofs.CompassQuadratic

/-! Refining the radius estimate by recording which coordinate
each Q translation skipped. Imbalance among the three counts
reduces the maximum possible length. -/
namespace Burau4.Compass

def misses : List Bool → ℤ × ℤ × ℤ
  | [] => (0,0,0)
  | d :: r =>
    let (x,y,z) := misses r
    if d then (z,x,y) else (y,z+1,x)

def spread (r : List Bool) : ℤ :=
  let (x,y,z) := misses r
  (x-y)^2 + (y-z)^2 + (z-x)^2

noncomputable section

theorem misses_spec (r : List Bool) :
    let (x,y,z) := misses r
    let q := (r.count false : ℤ)
    x+y+z = q ∧
    (1-2*(q-x) ≤ coord r 0 ∧ coord r 0 ≤ 1+2*(q-x)) ∧
    (-1-2*(q-y) ≤ coord r 1 ∧ coord r 1 ≤ -1+2*(q-y)) ∧
    (1-2*(q-z) ≤ coord r 2 ∧ coord r 2 ≤ 1+2*(q-z)) := by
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

theorem moment_spread (r : List Bool) :
    let q := (r.count false : ℤ)
    3*moment r + spread r ≤ 3 - 3*q + 2*q^2 := by
  induction r with
  | nil =>
    have he := congrArg (fun s => s.2.2.2) (scanMoment_spec [])
    simp [scanMoment] at he
    norm_num [spread,misses,← he]
  | cons d r ih =>
    have hh := misses_spec r
    unfold spread at ih ⊢
    rw [misses]
    generalize misses r = v at *
    obtain ⟨x,y,z⟩ := v
    dsimp only at ih hh
    cases d
    · simp [moment_q]
      linarith only [ih,hh.1,hh.2.2.2.1]
    · simp [moment_p]
      linarith only [ih]

theorem Square.spread_bound {r : List Bool} (h : Square r) :
    2*(r.length : ℤ) + 2*r.count false + spread r ≤ 2*(r.count false : ℤ)^2 := by
  have he := Square.moment_gap (r := r) (n := 0) h
  have hh := moment_spread r
  have hc : (r.count false : ℤ) + r.count true = r.length := by exact_mod_cast counts r
  dsimp only at hh
  linarith

theorem Square.short {r : List Bool} (h : Square r) :
    r.length + r.count false ≤ (r.count false)^2 := by
  have hh : 0 ≤ spread r := by
    unfold spread
    obtain ⟨x,y,z⟩ := misses r
    dsimp only
    positivity
  have : (r.length : ℤ) + r.count false ≤ (r.count false : ℤ)^2 := by
    linarith [h.spread_bound]
  exact_mod_cast this

theorem Square.short_minority {r : List Bool} (h : Square r) :
    r.length + minority r ≤ (minority r)^2 := by
  unfold minority
  rcases min_choice (r.count false) (r.count true) with he|he <;> rw [he]
  · exact h.short
  · have hh := h.flip_dir.short
    rwa [(flip_counts _).1,show (flip r).length = r.length from List.length_map _] at hh

end
end Burau4.Compass

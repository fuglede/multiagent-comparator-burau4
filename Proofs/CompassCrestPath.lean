import Proofs.CompassCrestDirections

/-! An inductive certificate on signed blocks with no Laurent calculations in the hypotheses. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

def next (i j k : ℤ) := limit (flip i j) j.natAbs (power j k)

inductive Path : ℤ → ℤ → F2 → Prop
  | start {i : ℤ} (hi : i≠0) (ho : i≠1) : Path i 0 (crossGen^i)
  | more {i j k p : ℤ} {x : F2} (tail : Path i p x) (hj : 2 ≤ |j|)
      (hk : Size (flip i j) (power j k))
      (hs : Safe (flip i j) j.natAbs p (power j k)) :
      Path j (next i j k) (crossGen^j*(axisGen^k*x))

variable {i j k p : ℤ} {x : F2}

theorem Path.carry (a : Path i p x) : Carry (view i x) p := by
  induction a with
  | start hi ho => exact initial_carry hi ho
  | more _ hj hk hs ih =>
    rw [read]
    exact ih.advance hk hs (by rw [abs_eq_max_neg] at hj; omega)

theorem Path.nonzero (a : Path i p x) : X x 2 0 ≠ 0 := by
  obtain ⟨_,_,f,_⟩ := a.carry.high.good.live
  have t := (f.c.peak f.ne).ne
  unfold view at t
  split at t <;> exact t

theorem Path.distinct (a : Path i p x) {u : F2} (hu : u ∈ H) :
    rho (foldFree x) ≠ rho (foldFree u) := by
  intro e
  apply a.nonzero
  rw [rho_eq.mpr e]
  exact (vertex_of_mem hu).side.2

theorem Path.reject (a : Path i p x) (hj : j≠0) (ho : j≠1)
    (hk : Size (flip i (-j)) (power (-j) k)) :
    ¬ accepts (vec (crossGen^(-j)*(axisGen^k*x))) := by
  rw [accepts_iff]
  have t := read i (-j) k x
  obtain ⟨n,h,rfl|rfl⟩ := signs hj ho
  · rw [view,ite_eq_left (by omega : -((n:ℤ)+1)<0),
      show (-((n:ℤ)+1)).natAbs = n+1 by omega,run_succ] at t
    have w := congrArg (fun r => r.swap.pair) t
    change vec _ = mirror _ at w
    rw [w,reach_mirror]
    exact a.carry.reject hk h
  · rw [view,ite_eq_right (by omega : ¬ - -(n:ℤ)<0),
      show (- -(n:ℤ)).natAbs = n by omega] at t
    change ¬ Reach (ofWord _).pair
    rw [t]
    exact a.carry.reject hk h

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest

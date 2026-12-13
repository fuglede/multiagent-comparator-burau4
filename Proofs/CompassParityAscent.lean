import Proofs.CompassParityScan

/-! The two scans give a decoder for positive products of arbitrary integer indices. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame

def stairWord (p : List ℤ) := Y (ascent (stairs p))

variable {i : ℤ} {p q : List ℤ}

theorem stair_cons (i : ℤ) (p : List ℤ) :
    stairWord (i::p) = generator (i+2*p.sum) (-1)*stairWord p := by
  rw [stairWord,stairs]
  exact Y_cons (i+2*p.sum) true _

theorem Unblocked.front (a : Unblocked (i::p)) :
    Readable (stairWord (i::p)) ∧
      Ends (frontCol (i+2*p.sum) (-1) (stairWord (i::p))) i p := by
  have mag : (-1 : ℤ).natAbs=1 := rfl
  induction p generalizing i with
  | nil =>
    rw [stair_cons,show stairWord []=1 from map_one exchange]
    have s : Ends (frontCol (i+2*([] : List ℤ).sum) (-1)
        (generator (i+2*([] : List ℤ).sum) (-1)*1)) i [] := by
      rw [mul_one,Balance.first_col,mag,run_succ,run_zero]
      exact Ends.start i
    exact ⟨.cons .one s.paired (by decide),s⟩
  | cons j p ih =>
    obtain ⟨f,s⟩ := ih a.tail
    rw [stair_cons]
    have g : Ends (frontCol (i+2*(j::p).sum) (-1)
        (generator (i+2*(j::p).sum) (-1)*stairWord (j::p))) i (j::p) := by
      rw [more_col _ (j+2*p.sum) _ (-1),mag,run_succ,run_zero,
        show power (-1) (i+2*(j::p).sum-(j+2*p.sum)) = -(i+j) by simp [power]; omega]
      exact s.advance a
    exact ⟨.cons f g.paired (by decide),g⟩

theorem Unblocked.readable (a : Unblocked p) : Readable (stairWord p) := by
  cases p with
  | nil => rw [show stairWord []=1 from map_one exchange]; exact .one
  | cons _ _ => exact a.front.1


theorem stair_eq (e : pathM p=pathM q) :
    rho (foldFree (stairWord p))=rho (foldFree (stairWord q)) ∧
    (stairWord p=stairWord q → p=q) := by
  have r (x : List ℤ) : residual 0 0 x=x := by
    induction x with
    | nil => rfl
    | cons i l ih => simp [residual,ih]
  obtain ⟨h,g⟩ := rep_transfer e 0 0
  rw [r,r] at h g
  unfold stairWord Y
  refine ⟨?_,fun u => g (exchange_injective u)⟩
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← map_inv,← map_mul,← map_inv,← map_mul]
  exact (Nielsen.reword_ker [.swapBasis] _).mpr h

theorem Unblocked.unique (a : Unblocked p) (b : Unblocked q) (e : pathM p=pathM q) : p=q :=
  (stair_eq e).2 (a.readable.injective b.readable (stair_eq e).1)

theorem positive_unique {v w : List Bool}
    (a : Unblocked (indices 0 v)) (b : Unblocked (indices 0 w))
    (h : Heights.positive v=Heights.positive w) : v=w := by
  obtain ⟨e,r⟩ := signature.mp (product_eq h)
  have f := recover_indices v 0
  rw [a.unique b e,r,recover_indices] at f
  exact f.symm
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

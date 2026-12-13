import Proofs.CompassParityCriterion

/-! With the signs prescribed, one end of the last column identifies the first level. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

def orient (b : Bool) (i : ℤ) := if b then -i else i

def side (b : Bool) (v : Col) := if b then v.dual else v

def ClearAt (b : Bool) (p : List ℤ) := Clear (p.map (orient b))

variable {b : Bool} {i j : ℤ} {p q : List ℤ} {x y : F2}

theorem ClearAt.tail (a : ClearAt b (i::p)) : ClearAt b p := by
  cases p with
  | nil => trivial
  | cons j p => exact a.1

theorem side_step (b : Bool) (i j : ℤ) (v : Col) :
    side b (Col.step (pivot false (-(i+j)) v)) =
      Col.step (pivot false (-(orient b i+orient b j)) (side b v)) := by
  cases b
  · rfl
  simp only [side,orient,ite_true,dual_step,dual_pivot]
  rw [show -(-i + -j) = - -(i+j) by omega]

theorem ClearAt.front (a : ClearAt b (i::p)) :
    ∃ h, Memory (side b (frontCol (i+2*p.sum) (-1) (stairWord (i::p))))
      h (orient b i) (state ((i::p).map (orient b))) := by
  have mag : (-1 : ℤ).natAbs=1 := rfl
  induction p generalizing i with
  | nil =>
    rw [stair_cons,show stairWord []=1 from map_one exchange,mul_one,
      Balance.first_col,mag,run_succ,run_zero]
    cases b
    · exact (Ends.start i).upper
    exact (Ends.start i).lower
  | cons j p ih =>
    obtain ⟨_,m⟩ := ih a.tail
    obtain ⟨h,_,n⟩ := m.advance (i:=orient b i) a.2
    rw [stair_cons,more_col _ (j+2*p.sum) _ (-1),mag,run_succ,run_zero,
      show power (-1) (i+2*(j::p).sum-(j+2*p.sum)) = -(i+j) by simp [power]; omega]
    rw [show Crest.flip (-1) (-1) = false by decide, side_step]
    exact ⟨h,n⟩

theorem identify_level {k h l : ℤ}
    (a : LevelAt (side b (frontCol i k x)) h)
    (c : LevelAt (side b (frontCol j k y)) l)
    (e : output x=output y) : i=j := by
  rw [col_change i j k k e,show Crest.flip k k=false by simp [Crest.flip]] at a
  have t {v : Col} {z : ℤ} (u : LevelAt (pivot false z v) h)
      (w : LevelAt v l) : z=0 := by
    have := (w.x.shift (-z)).unique u.x
    have := w.c.unique u.c
    omega
  have g : power k (i-j)=0 := by
    cases b
    · simp only [side,Bool.false_eq_true,ite_false] at a c
      exact t a c
    simp only [side,ite_true,dual_pivot] at a c
    exact neg_eq_zero.mp (t a c)
  unfold power at g; split at g <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

import Proofs.CompassOffsetsRead

/-! The required exponent length depends only on the end with negative oriented displacement. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {v w : Col} {p f m i j k l : ℤ} {d : Bool} {n : ℕ} {a : Profile}

theorem comparison {b : Profile} (x : records a v) (y : records b v.dual)
    (u : ready a) (t : ready b) (e : CrossBound v) :
    a.rise ≤ b.rise + b.fall := by
  obtain ⟨_,_,_,g,_,r,_⟩ := x.data u
  obtain ⟨_,_,_,h,s,l,z⟩ := y.data t
  have := s.le (g.cross h e)
  omega

def threshold (a : Profile) (d : Bool) (k : ℤ) :=
  if k=1 then if d then 2 else 2+a.rise+a.fall
  else if k=2 ∧ d=true then 1+a.rise else 3

def enough (a b : Profile) (d : Bool) (k : ℤ) (n : ℕ) :=
  ready (grow n (shift a d k)) ∧ ready (grow n (shift b d (-k)))

theorem one_iff {b : Profile} (u : ready a) (t : ready b)
    (w : a.rise ≤ b.rise + b.fall) :
    enough a b d 1 n ↔ threshold b d 1 ≤ n := by
  unfold ready at u t
  cases d <;> simp [enough,ready,grow,shift,upOne,downOne,threshold] <;> omega

theorem two_iff {b : Profile} (u : ready a) (t : ready b) :
    enough a b d 2 n ↔ threshold b d 2 ≤ n := by
  unfold ready at u t
  cases d <;> simp [enough,ready,grow,shift,threshold] <;> omega

theorem far_iff {b : Profile} (l : 3≤k) :
    enough a b d k n ↔ threshold b d k ≤ n := by
  have x : shift a d k=⟨1,1⟩ := by unfold shift; split_ifs <;> first | rfl | omega
  have y : shift b d (-k)=⟨0,0⟩ := by unfold shift; split_ifs <;> first | rfl | omega
  have z : threshold b d k=3 := by unfold threshold; split_ifs <;> first | rfl | omega
  simp only [enough,x,y,z,ready,grow]
  omega

theorem positive_iff {b : Profile} (u : ready a) (t : ready b)
    (w : a.rise ≤ b.rise + b.fall) (l : 0<k) :
    enough a b d k n ↔ threshold b d k ≤ n := by
  rcases show k=1 ∨ k=2 ∨ 3≤k by omega with rfl|rfl|h
  · exact one_iff u t w
  · exact two_iff u t
  exact far_iff h



def required (s : EndsAt) (d : Bool) (k : ℤ) :=
  threshold (if k<0 then s.top else s.bottom) d |k|

theorem required_ge (s : EndsAt) (e : valid s) (d : Bool) (k : ℤ) : 2≤required s d k := by
  simp only [valid,ready] at e
  unfold required threshold
  split_ifs <;> omega

theorem required_iff {s : EndsAt} (h : Correct s v) (u : valid s) (l : k≠0) :
    valid (advance s d k n) ↔ required s d k ≤ n := by
  have b := norm_bound h.orbit
  change enough s.top s.bottom d k n ↔ _
  unfold required
  by_cases z : k<0
  · rw [ite_eq_left z,abs_of_neg z]
    rw [show enough s.top s.bottom d k n ↔ enough s.bottom s.top d (-k) n by
      rw [enough,enough,neg_neg,and_comm]]
    apply positive_iff u.2 u.1 _ (by omega)
    apply comparison h.bottom _ u.2 u.1 b.dual
    rw [Col.dual_dual]
    exact h.top
  rw [ite_eq_right z,abs_of_pos (by omega : 0<k)]
  exact positive_iff u.1 u.2 (comparison h.top h.bottom u.1 u.2 b) (by omega)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets

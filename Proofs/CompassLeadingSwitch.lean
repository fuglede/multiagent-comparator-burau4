import Proofs.CompassLeadingScan

/-! A strict gap between the absolute second coefficients survives every reduced sign change. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent
noncomputable section

def margin (t : Track) :=
  (t.c.a=1 ∧ |t.y.m|<t.c.m) ∨ (t.c.a= -1 ∧ |t.y.m|< -t.c.m)

variable {t : Track} {k : ℤ}

theorem margin.ne (e : margin t) : t.c.a≠0 := by
  unfold margin at e; omega

theorem margin.clear (e : margin t) : t.repeats=false := by
  simp [Track.repeats]
  unfold margin at e; rw [abs_eq_max_neg] at e; omega

theorem margin.reverse (e : margin t) (u : k≠0) : margin (t.update true k) := by
  have n := e.ne
  have a : -t.c.a≠0 := neg_ne_zero.mpr n
  rcases lt_or_gt_of_ne u with h|h
  · have l : k+t.c.h≠t.c.h := by omega
    simp [margin,Track.update,Track.x,Two.move,Two.combine,Two.atHeight,n,a,
      max_eq_left (by omega : t.c.h≥k+t.c.h),l]
    unfold margin at e
    split_ifs <;> omega
  have l : t.c.h≠k+t.c.h := by omega
  simp [margin,Track.update,Track.x,Two.move,Two.combine,Two.atHeight,n,a,
    max_eq_right (by omega : t.c.h≤k+t.c.h),l]
  unfold margin at e
  split_ifs <;> omega



theorem margin.straight (e : margin t) (u : t.y.a=0 ∨ k+t.y.h ≤ t.c.h-2) :
    margin (t.update false k) := by
  have n := e.ne
  have j : t.c.combine (t.y.move k)=⟨t.c.h+1,t.c.a,t.c.m+t.c.a⟩ := by
    by_cases h : t.y.a=0
    · simp [Two.combine,Two.atHeight,Two.move,h,n]
    simp [Two.combine,Two.atHeight,Two.move,h,n,max_eq_left (by omega : t.c.h≥k+t.y.h),
      show k+t.y.h≠t.c.h by omega,show k+t.y.h≠t.c.h-1 by omega]
  simp only [margin,Track.update,ite_false,Bool.false_eq_true,j]
  simp only [Track.x,Two.move]
  unfold margin at e
  simp only [abs_eq_max_neg] at e ⊢
  omega

theorem margin.first (b : Bool) : margin (Leading.first b) := by
  simp [margin,Leading.first]

def stable (b : Bool) (p : Parity.Letter) (w : Walk) :=
  ∃ t, scanTwo b p w=some t ∧ margin t

theorem stable.passes {b : Bool} {p : Parity.Letter} {w : Walk} (a : stable b p w) :
    Leading.passes b (p::w)=true :=
  Option.isSome_iff_exists.mpr ⟨_,a.choose_spec.1⟩

theorem stable.more {b : Bool} {p q : Parity.Letter} {w : Walk}
    (a : scanTwo b q w=some t) (u : margin (t.next b p q)) :
    stable b p (q::w) := by
  exact ⟨_,by simp [scanTwo,a,u.ne,u.clear],u⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Leading

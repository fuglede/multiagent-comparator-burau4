import Proofs.CompassPoleRepair

/-! Recover a single erased letter using only integer arithmetic. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def letter (v w : Walk) : ℤ × Bool :=
  let p := repair v w 1
  (p.1,decide (p.2<0))

theorem letter_eq {i : ℤ} {d : Bool} {v w : Walk} (hi : i≠0) (ho : i≠1)
    (a : accepts (vec (Y (v ++ (i,d)::w)))) : letter v w = (i,d) := by
  rw [Y_append,Y_cons,← mul_assoc] at a
  have e := repair_eq hi ho (by cases d <;> decide : parity (sign d)= -1) a
  rw [show |sign d|=1 by cases d <;> decide] at e
  rw [letter,e]
  cases d <;> rfl

def restore (w : Walk) := letter [] w :: w

structure Seed (w : Walk) : Prop where
  length : 3 ≤ w.length
  first : (accumulate w).p ≠ 0
  second : (collectData w).c ≠ 0
  candidate : Filtered (restore w)

theorem Seed.reject {w : Walk} (s : Seed w) : ¬scan w :=
  fun a => s.first (arithmetic_test ((scan_iff _).mp a)).1

theorem erase_head {i : ℤ} {d : Bool} {w : Walk} (h : Outer ((i,d)::w))
    (a : accepts (vec (Y ((i,d)::w)))) : restore w = (i,d)::w ∧ Seed w := by
  obtain ⟨hi,ho⟩ := h.first _ _ _ rfl
  have e : restore w = (i,d)::w := by rw [restore,letter_eq (v:=[]) hi ho a]
  have f := filtered h a
  refine ⟨e,?_,?_,?_,?_⟩
  · have := f.long; simp at this; exact this
  · intro hn
    have t := f.arithmetic.1
    simp only [accumulate,combine,entry,hn,add_zero] at t
    exact mul_ne_zero (sign_nonzero d) (ne_of_gt (costs hi ho).pos) t
  · intro hn
    have t := f.jet.1
    simp only [collectData,join,datum,block,hn,add_zero,
      show parity (sign d) = -1 by cases d <;> decide] at t
    rcases data_sign w with g|g <;> rw [g] at t <;> omega
  · rw [e]; exact f



theorem faithful_iff_seed :
    Function.Injective rho ↔ ∀ w : Walk, Seed w → ¬scan (restore w) := by
  rw [faithful_iff_outer]
  constructor
  · intro h w s a
    exact h _ s.candidate.toOuter ((scan_iff _).mp a)
  · rintro h (_|⟨⟨i,d⟩,w⟩) g a
    · exact g.off rfl
    obtain ⟨e,s⟩ := erase_head g a
    apply h w s
    rw [e,scan_iff]; exact a

theorem seed_witness {w : Walk} (s : Seed w) (a : scan (restore w)) :
    testBraid (Y (restore w)) ≠ 1 ∧ rho (testBraid (Y (restore w))) = 1 :=
  counterexample s.candidate.toRemaining a

theorem unfaithful_iff_seed :
    (∃ b : Braid, b ≠ 1 ∧ rho b = 1) ↔ ∃ w : Walk, Seed w ∧ scan (restore w) := by
  constructor
  · rintro ⟨b,hb,h⟩
    by_contra! e
    exact hb (faithful_iff_seed.mpr e (h.trans (map_one rho).symm))
  · rintro ⟨w,s,a⟩
    exact ⟨_,seed_witness s a⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole

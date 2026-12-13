import Proofs.CompassNineColor

/-! A cut inequality for the nine starting states. It only uses
the value and derivative at the cube root and the degree equation. -/
namespace Burau4.Compass.Nine
noncomputable section

theorem telescope (x : Color) (w : List Bool) :
    value x + w.length * gain (pop x) ≤ factorAt (pop x) * score x w +
      36 * errors x w + value (carry x w) := by
  induction w with
  | nil => simp [score,increment,weight,fees,hits,carry,errors]
  | cons d w ih =>
    have hh := scored (carry x w) d
    rw [pop_carry] at hh
    rw [List.length_cons,Nat.cast_succ,add_mul,one_mul,score_cons,mul_add,errors,carry]
    omega

def regular (w : List Bool) := ∀ i, finish i w = i ∧ increment i w = 0

variable {w : List Bool}

theorem cut (hr : regular w) (x : Color) :
    w.length * gain (pop x) ≤ 36 * errors x w := by
  have he : carry x w = x := by
    funext i
    have := carried x w i
    rwa [(hr i).1] at this
  have hs : score x w = 0 := by simp [score,fun i => (hr i).2]
  have := telescope x w
  rw [hs,mul_zero,he] at this
  omega

theorem regular_of_jet {a : ℕ} (ht : scalarJet w a)
    (ha : 3*a = 2*w.count true + w.count false) : regular w := by
  intro i
  obtain ⟨hs,_,hf⟩ := (exact_iff _ _).mp ht i
  refine ⟨hs,?_⟩
  have hh := fee_weight i w
  rw [hs] at hh
  unfold increment
  omega

theorem regular_of_joint (h : joint w) : regular (w++w) := by
  refine regular_of_jet h.2.2 ?_
  have hc := h.1
  have := counts w
  rw [List.count_append,List.count_append]
  unfold Closed at hc
  unfold high
  omega

theorem regular_of_square (h : Square w) : regular (w++w) := by
  have hm := Square.moment_eq (n := 0) (r := w) h
  have he : pencil (w++w) = scalar (high w * 2) := by rw [pencil_append,← pow_two,h.eq]
  exact regular_of_joint (w := w) ⟨h.closed,by simpa using hm,by simp [scalarJet,valueM,derivM,he]⟩

theorem cut_bounds (hr : regular w) (x : Color) :
    (0 < pop x → pop x < 9 → (w.length : ℤ) ≤ 9 * errors x w) ∧
    (3 ≤ pop x → pop x ≤ 6 → (w.length : ℤ) ≤ 6 * errors x w) := by
  have hh := cut hr x
  unfold gain at hh
  split_ifs at hh <;> omega

end
end Burau4.Compass.Nine

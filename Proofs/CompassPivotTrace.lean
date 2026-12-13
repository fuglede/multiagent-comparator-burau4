import Proofs.CompassPivotThree

/-! A single cyclic polynomial tests all even closed words, including the zero-winding class. -/
namespace Burau4.Compass.Pivot
open Polynomial Matrix
noncomputable section

open ReflectionWords NormalizedReflectionFrame

theorem route_form (L : List Color) :
    ReflectionWords.eval L ∈ isometries ∧
      (ReflectionWords.eval L).val.det = (-1 : R)^L.length := by
  induction L with
  | nil => simp [ReflectionWords.eval]
  | cons i L ih =>
    rw [show ReflectionWords.eval (i::L) = reflection i * ReflectionWords.eval L from rfl]
    have hi : reflection i ∈ isometries := odd_isometry _
    have hd : (reflection i).val.det = -1 := odd_det _
    exact ⟨isometries.mul_mem hi ih.1,by
      rw [Units.val_mul,det_mul,hd,ih.2,List.length_cons,pow_succ']⟩

theorem trace_even_iff {w : List Bool} (hc : Closed w) (ho : Even w.length) :
    trace (pencil w) = 3*X^high w ↔ pencil w = scalar (high w) := by
  have hh := power_iff none hc 1
  rw [pow_one,pow_one,mul_one] at hh
  obtain ⟨hi,hd⟩ := route_form (route none w)
  rw [route_length,ho.neg_one_pow] at hd
  rw [← hh,← trace_three hi hd,← incl_injective.eq_iff,trace_pencil hc,map_mul,map_ofNat,
    map_pow,incl_X,mul_comm (3 : R),mul_right_inj' (pow_ne_zero _ (left_ne_zero_of_mul_eq_one uz))]

theorem balanced_trace_iff {w : List Bool} (hp : 0 < w.count false)
    (he : w.count true = w.count false) :
    trace (pencil w) = 3 * X^(w.count false) ↔ IdentityCycle w := by
  have := counts w
  have hc : Closed w := by unfold Closed; omega
  have ht : high w = w.count false := by unfold high; omega
  rw [← ht,trace_even_iff hc (Nat.even_iff.mpr (by omega)),ht]
  exact ⟨fun h => ⟨hp,he,h⟩,IdentityCycle.eq⟩

theorem faithful_iff_cyclic_trace :
    Faithful ↔ ∀ n, 21 ≤ n → ∀ s ∈ family n,
      trace (pencil (s++[false])) ≠ 3*X^n := by
  constructor
  · intro hf n hn s hs
    have hh : (s++[false]).count false = n := by simpa using hs.2.1
    have he : (s++[false]).count true = n := by simpa using hs.1
    rw [← hh,ne_eq,balanced_trace_iff (by omega) (he.trans hh.symm)]
    exact fun h => corner_ne hf s (corner_zero_of_scalar h.eq)
  · intro ht
    by_contra hf
    obtain ⟨n,hn,s,hs,hh⟩ := failure_balanced hf
    have he : (s++[false]).count false = n := by simpa using hs.2.1
    exact ht n hn s hs (he ▸ (balanced_trace_iff hh.positive hh.equal).mpr hh.toIdentityCycle)

end
end Burau4.Compass.Pivot

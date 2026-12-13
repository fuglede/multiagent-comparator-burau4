import Proofs.CompassLineSigns

/-! At the fixed state of P the two off-axis coordinates
also vanish at -1, saving one degree in the gap bound. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

private theorem top_zero {f : ℤ[X]} {n : ℕ} (h : X^n ∣ f) (hd : f.natDegree ≤ n)
    (hv : eval (-1) f = 0) : f = 0 := by
  obtain ⟨p,rfl⟩ := h
  by_cases hp : p = 0
  · rw [hp,mul_zero]
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hp,natDegree_X_pow] at hd
  rw [eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)] at hv ⊢
  simp at hv
  simp [hv]

theorem state_replicate (w : List Bool) (n : ℕ) (hs : state w = .A) :
    state (List.replicate n true ++ w) = .A := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [List.replicate_succ,List.cons_append,state,ih]; rfl

theorem NearP.idle {w : List Bool} {n a : ℕ} (h : NearP n (rightSide w))
    (ha : Below a (rightSide w)) (hn : a ≤ n) (hs : state w = .A) :
    size true (rightSide w) = 0 := by
  have he : value w 0 = value w 1 ∧ value w 1 = -value w 2 := by
    rw [state_spec,classify] at hs
    have := sq_eq_one_iff.mp (value_sq w 0)
    have := sq_eq_one_iff.mp (value_sq w 2)
    split_ifs at hs
    omega
  unfold value at he
  generalize rightSide w = Z at *
  have hf : (X * Z 0 0 + Z 1 0).natDegree ≤ a+1 :=
    natDegree_add_le_of_degree_le (natDegree_mul_le.trans
      (by rw [natDegree_X]; have := ha.1; omega)) (ha.2.1.trans (Nat.le_succ _))
  have hg := natDegree_add_le_of_degree_le ha.2.1 (lower_X ha.2.2)
  have hh := top_zero h.1 (hf.trans (by omega)) (by simp [he.1])
  have hi := top_zero h.2 (hg.trans hn) (by simp [he.2])
  have hb : Z 1 0 = -(X*Z 0 0) := by linear_combination hh
  have hc : Z 2 0 = X*Z 0 0 := by linear_combination hi - hb
  simp [size,off,axis,disc,projector,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,hb,hc]
  ring

theorem MinimalLine.idle_bound {l r : List Bool} {n a : ℕ}
    (h : MinimalLine (run l true n r)) (hp : link (run l true n r) = phase (run l true n r) a * disc)
    (hs : state r = .A) : n ≤ a+1 := by
  by_contra! hn
  have hh := h.returns.height hp
  have hz := (near_run r n).idle (Below.suffix (l := l) hh) (by omega) (state_replicate r n hs)
  rw [rightSide,pencil_append,mul_assoc,← rightSide] at hz
  have he := (ratio_run true (rightSide r) n).1
  change size true _ = X^(2*n) * size true _ at he
  rw [he] at hz
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (h.plane (by omega)) hz

end
end Burau4.Compass.OpenSlot

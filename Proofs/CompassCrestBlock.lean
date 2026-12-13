import Proofs.CompassCrestSwitch

/-! Only a negative short run can leave a restriction at the upper end of a Laurent column. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

def Limit (v : Col) (p : ℤ) := ∀ m, 0 ≤ p ∨ m ≤ -p → Good v m

def limit (d : Bool) (n : ℕ) (k : ℤ) :=
  if n=2 then (if d then k else k + (if k<0 then -1 else 1)) else 0

def Size (d : Bool) (k : ℤ) := 2 ≤ |k| ∧ (d = true → 3 ≤ |k|)

def Pass (d : Bool) (n : ℕ) (p k : ℤ) :=
  d = true → n=2 → p<0 → p ≤ k

variable {v : Col} {p k : ℤ} {n : ℕ} {d : Bool}

theorem Limit.good (g : Limit v p) : Good v 0 := g _ (by omega)

theorem Stable.limitOf (s : Stable v) (q : ℤ) : Limit v q := fun m _ => s m

theorem straight_fall {m : ℤ} (g : Good v m) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    Limit (Col.run n (pivot false (-k) v)) (limit false n (-k)) := by
  have t := g.straight hk
  by_cases e : n=2
  · subst n
    intro m hm
    simp only [limit,ite_true,Bool.false_eq_true,ite_false,ite_eq_left (show -k<0 by omega)] at hm
    exact t.weaken (by omega)
  rw [show n=n-2+1+1 by omega,Col.run,Function.iterate_succ_apply,Function.iterate_succ_apply]
  exact (t.live.more (by omega : 0 < n-2)).limitOf _

theorem Limit.block (g : Limit v p) (hk : Size d k) (hn : 2 ≤ n) (e : Pass d n p k) :
    Limit (Col.run n (pivot d k v)) (limit d n k) := by
  unfold Size at hk
  simp only [abs_eq_max_neg] at hk
  by_cases h : 0 < k
  · exact (g.good.rise_block d (by omega : 2 ≤ k) hn).limitOf _
  rw [← neg_neg k]
  cases d
  · exact straight_fall g.good (by omega) hn
  have hx : 3 ≤ -k := by have := hk.2 rfl; omega
  by_cases ht : n=2
  · subst n
    have h' := e rfl rfl
    have t := ((g (-k) (by omega)).switch hx).2 le_rfl
    intro m hm
    simp only [limit,ite_true] at hm
    exact t.weaken (by omega)
  exact ((g.good.fall_block true hx hn).2.1 (by omega)).limitOf _

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest

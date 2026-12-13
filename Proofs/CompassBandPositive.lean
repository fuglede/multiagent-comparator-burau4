import Proofs.CompassBandAscent

/-! One outlier of any size, or two unit outliers, suffice for positive rigidity. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven NormalizedReflectionFrame

def descent (p : List ℤ) := p.reverse.map (fun i => (i,false))

theorem reverse_plain (p : List ℤ) : plain (descent p) = (plain (ascent p))⁻¹ := by
  induction p with
  | nil => simp [plain,ascent,descent]
  | cons i p ih =>
    have he (v w : Walk) : plain (v++w) = plain v * plain w :=
      exchange_injective (by rw [map_mul]; exact Y_append v w)
    rw [show descent (i::p) = descent p ++ [(i,false)] by simp [descent],he,ih]
    simp [ascent,plain,mul_inv_rev,mul_assoc]

def misses (l : List ℤ) := l.filter (fun i => decide (i ≠ 0 ∧ i ≠ 1))

theorem outside_join (p q : List ℤ) :
    outside true (ascent p ++ descent q) = misses p ∧
    part true gap (ascent p ++ descent q) = (p.map gap).sum := by
  induction p with
  | nil =>
    simp only [ascent,List.map_nil,List.nil_append,misses,List.filter_nil,List.map_nil,
      List.sum_nil,outside,descent]
    induction q.reverse with
    | nil => exact ⟨rfl,rfl⟩
    | cons i l ih =>
      rw [List.map_cons,out,part]
      split <;> simp [pick,ih.1,ih.2]
  | cons i p ih =>
    change outside true ((i,true)::(ascent p ++ descent q)) = _ ∧
      part true gap ((i,true)::(ascent p ++ descent q)) = _
    unfold outside misses at *
    rw [out,part]
    split
    next hi => rcases hi with rfl|rfl <;> simp [ih.1,ih.2]
    next hi =>
      simp only [not_or] at hi
      simp [hi.1,hi.2,ih.1,ih.2,pick]

def Spread (p : List ℤ) : Prop :=
  ∀ m r : ℤ, 2 ≤ (misses (residual m r p)).length ∧
    3 ≤ ((residual m r p).map gap).sum

theorem pathM_spread {p q : List ℤ} (h : pathM p = pathM q) (hn : p ≠ q) :
    Spread (stairs p) := by
  intro m r
  let u := residual m r (stairs p)
  let v := residual m r (stairs q)
  have he : Y (ascent u ++ descent v) = exchange (plain (ascent u) * (plain (ascent v))⁻¹) := by
    rw [Y_append,Y,Y,map_mul,reverse_plain,map_inv]
  obtain ⟨a,b⟩ := rep_transfer h m r
  have hh : folded (Y (ascent u ++ descent v)) = 1 := by
    rw [he,← rho_eq_one_iff]
    exact (Nielsen.reword_ker [.swapBasis] _).mpr a
  have hk : Y (ascent u ++ descent v) ≠ 1 := by
    rw [he]
    intro hx
    exact hn (b (mul_inv_eq_one.mp (exchange_injective (hx.trans (map_one _).symm))))
  have g := repeated hk hh true
  rw [(outside_join _ _).1,(outside_join _ _).2] at g
  exact g

theorem translated (m r z : ℤ) (p : List ℤ) :
    residual m (r-z) (p.map (· - z)) = residual m r p := by
  induction p generalizing r with
  | nil => rfl
  | cons i p ih =>
    rw [List.map_cons,residual,residual,sub_sub_sub_cancel_right,
      show r-z+m = r+m-z by omega,ih]

theorem positive_spread {v w : List Bool} (h : Heights.positive v = Heights.positive w) (hn : v ≠ w) :
    Spread (profile v) := by
  obtain ⟨he,hr⟩ := signature.mp (product_eq h)
  have hi : indices 0 v ≠ indices 0 w := by
    intro hi
    have hu := recover_indices v 0
    rw [hi,hr,recover_indices] at hu
    exact hn hu.symm
  intro m r
  have hh := pathM_spread he hi m (r-rest 0 v)
  rwa [stairs_indices,translated] at hh

theorem positive_rigid {v w : List Bool} (m r : ℤ)
    (hf : (misses (residual m r (profile v))).length ≤ 1 ∨
      ((residual m r (profile v)).map gap).sum ≤ 2)
    (h : Heights.positive v = Heights.positive w) : v = w := by
  by_contra hn
  obtain ⟨a,b⟩ := positive_spread h hn m r
  omega

end
end Burau4.Compass.Signal.Band

import Proofs.CompassAnchor

/-! An exact pair count and a quadratic bound for arbitrary
corner zeros. The extra initial Q depends on one endpoint sign. -/
namespace Burau4.Compass
noncomputable section

theorem corner_pairs {w : List Bool} (hz : pencil w 0 0 = 0) :
    let q := (w.count false : ℤ)
    2*(w.length : ℤ) + 2*residue w + spread (anchored w) + 12*badPairs (anchored w) =
      2*q^2 + (if coord w 0 = 1 then 2*q+2 else -2*q) := by
  have he := corner_moment hz
  have hc : (w.count false : ℤ) + w.count true = w.length := by exact_mod_cast counts w
  have hd := deficit_eq (anchored w)
  unfold deficit at hd
  dsimp only at hd ⊢
  by_cases h : coord w 0 = 1
  · simp only [anchored,ite_eq_left h,List.count_cons_self,Nat.cast_succ] at he hd ⊢
    linarith only [he,hd,hc]
  · simp only [anchored,ite_eq_right h] at he hd ⊢
    linarith only [he,hd,hc]

theorem corner_length_bound {w : List Bool} (hz : pencil w 0 0 = 0) :
    w.length + residue w + 6*badPairs (anchored w) ≤
      (w.count false)^2 + w.count false + 1 := by
  have hd : 0 ≤ spread (anchored w) := by
    unfold spread
    obtain ⟨x,y,z⟩ := misses (anchored w)
    dsimp only
    positivity
  have he := corner_pairs hz
  have hh : (w.length : ℤ) + residue w + 6*badPairs (anchored w) ≤
      (w.count false : ℤ)^2 + w.count false + 1 := by
    dsimp only at he
    split_ifs at he <;> omega
  exact_mod_cast hh

theorem corner_short {w : List Bool} (hz : pencil w 0 0 = 0) :
    w.length ≤ (w.count false)^2 + w.count false := by
  have he := corner_length_bound hz
  have hn := (corner_center hz).1
  omega

theorem corner_short_minority {w : List Bool} (hz : pencil w 0 0 = 0) :
    w.length ≤ (minority w)^2 + minority w := by
  unfold minority
  rcases min_choice (w.count false) (w.count true) with he|he <;> rw [he]
  · exact corner_short hz
  · have hh := corner_short ((flip_corner w).mpr hz)
    rwa [(flip_counts _).1,show (flip w).length = w.length from List.length_map _] at hh

end
end Burau4.Compass

import Proofs.CompassCongruence

/-! The integer correction counts pairs of Q's with intervening
P count minus Q count equal to 2 or 3 modulo six. -/
namespace Burau4.Compass

/-- Count Q's by the signed length of the prefix strictly before them. -/
def hist : List Bool → Fin 6 → ℕ
  | [], _ => 0
  | true::r, i => hist r (i-1)
  | false::r, i => hist r (i+1) + if i = 0 then 1 else 0

def badPairs : List Bool → ℕ
  | [] => 0
  | true::r => badPairs r
  | false::r => badPairs r + hist r 2 + hist r 3

noncomputable section

theorem hist_count (r : List Bool) :
    r.count false = hist r 0 + hist r 1 + hist r 2 + hist r 3 + hist r 4 + hist r 5 := by
  induction r with
  | nil => rfl
  | cons d r ih =>
    cases d <;> simp only [hist,show (0 : Fin 6)-1 = 5 by decide] <;> norm_num <;> omega

theorem hist_misses (r : List Bool) :
    misses r = ((hist r 2 : ℤ)+hist r 5,(hist r 0 : ℤ)+hist r 3,(hist r 1 : ℤ)+hist r 4) := by
  induction r with
  | nil => simp [hist,misses]
  | cons d r ih =>
    cases d <;> simp only [hist,show (0 : Fin 6)-1 = 5 by decide] <;> norm_num [misses,ih] <;> omega

theorem hist_coord (r : List Bool) :
    let h := fun i => (hist r i : ℤ)
    coord r 0 = 1 + 2*(h 0+h 1-h 3-h 4) ∧
    coord r 1 = -1 + 2*(h 4+h 5-h 1-h 2) ∧
    coord r 2 = 1 + 2*(h 2+h 3-h 0-h 5) := by
  induction r with
  | nil => norm_num [hist,coord,show pencil [] = 1 from rfl,projector]
  | cons d r ih =>
    dsimp only at ih
    cases d
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_q r) |>.imp_right Prod.mk.inj
      simp only [hist]
      norm_num [ha,hb,hc]
      omega
    · obtain ⟨ha,hb,hc⟩ := Prod.mk.inj (coord_p r) |>.imp_right Prod.mk.inj
      simp only [hist,show (0 : Fin 6)-1 = 5 by decide]
      norm_num [ha,hb,hc]
      omega

theorem deficit_eq (r : List Bool) : deficit r = 12 * (badPairs r : ℤ) := by
  induction r with
  | nil =>
    have he := congrArg (fun s => s.2.2.2) (scanMoment_spec [])
    simp [scanMoment] at he
    norm_num [deficit,spread,misses,← he,badPairs]
  | cons d r ih =>
    cases d
    · rw [deficit_q,ih,hist_misses,hist_count,(hist_coord r).2.2,badPairs]
      dsimp only
      omega
    · exact (deficit_p _).trans ih

theorem Square.pair_identity {r : List Bool} (h : Square r) :
    2*(r.length : ℤ) + 2*r.count false + spread r + 12*badPairs r =
      2*(r.count false : ℤ)^2 := by
  have he := Square.moment_gap (r := r) (n := 0) h
  have hc : (r.count false : ℤ) + r.count true = r.length := by exact_mod_cast counts r
  rw [← deficit_eq]
  unfold deficit
  dsimp only
  rw [Nat.cast_zero] at he
  linear_combination he - hc


open scoped Fin.CommRing

def signedLength (r : List Bool) : Fin 6 :=
  (r.count true : Fin 6) - r.count false

theorem hist_pos (l r : List Bool) : 0 < hist (l ++ false :: r) (signedLength l) := by
  induction l with
  | nil => simp [signedLength,hist]
  | cons d l ih =>
    cases d
    · have he : signedLength (false::l) + 1 = signedLength l := by
        simp [signedLength,sub_add_eq_sub_sub]
      rw [List.cons_append,hist,he]
      omega
    · have he : signedLength (true::l) - 1 = signedLength l := by
        simp [signedLength]
        ring
      rw [List.cons_append,hist,he]
      exact ih

theorem pair_inside (l s r : List Bool) (hs : signedLength s = 2 ∨ signedLength s = 3) :
    0 < badPairs (l ++ false :: (s ++ false :: r)) := by
  induction l with
  | nil =>
    have he := hist_pos s r
    rw [List.nil_append,badPairs]
    rcases hs with h|h <;> rw [h] at he <;> omega
  | cons d l ih => cases d <;> rw [List.cons_append,badPairs] <;> omega

end
end Burau4.Compass

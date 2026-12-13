import Proofs.CompassRequired

/-! On a run of length 2 mod 6 the endpoints themselves cost one
pair. On a run of length 5 mod 6 each Q in the third residue class
costs a pair with one of those endpoints. -/
namespace Burau4.Compass
open scoped Fin.CommRing
noncomputable section

theorem hist_skip (n : ℕ) (r : List Bool) (i : Fin 6) :
    hist (List.replicate n true ++ r) i = hist r (i-n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,hist,ih,Nat.cast_succ]
    congr 1
    ring

theorem pairs_skip (n : ℕ) (r : List Bool) :
    badPairs (List.replicate n true ++ r) = badPairs r := by
  induction n with
  | zero => rfl
  | succ n ih => rwa [List.replicate_succ,List.cons_append,badPairs]

theorem gap_two {n : ℕ} (hn : n % 6 = 2) (r : List Bool) :
    badPairs (gapWord n r) =
      badPairs r + hist r 2 + hist r 3 + hist r 1 + hist r 2 + 1 := by
  have he : (n : Fin 6) = 2 := Fin.ext (by rw [Fin.val_natCast,hn]; rfl)
  simp only [gapWord,badPairs,pairs_skip,hist_skip,he,hist]
  norm_num
  omega

theorem gap_five {n : ℕ} (hn : n % 6 = 5) (r : List Bool) :
    badPairs (gapWord n r) =
      badPairs r + hist r 2 + hist r 3 + hist r 4 + hist r 5 := by
  have he : (n : Fin 6) = 5 := Fin.ext (by rw [Fin.val_natCast,hn]; rfl)
  simp only [gapWord,badPairs,pairs_skip,hist_skip,he,hist]
  norm_num
  rw [show (-2 : Fin 6) = 4 from rfl,show (-1 : Fin 6) = 5 from rfl]

theorem gap_five_misses {n : ℕ} (hn : n % 6 = 5) (r : List Bool) :
    (misses (gapWord n r)).1 ≤ (badPairs (gapWord n r) : ℤ) := by
  have he : (n : Fin 6) = 5 := Fin.ext (by rw [Fin.val_natCast,hn]; rfl)
  rw [gap_five hn,hist_misses]
  simp only [gapWord,hist,hist_skip,he]
  norm_num
  rw [show (-1 : Fin 6) = 5 from rfl]
  omega

theorem lower_spread (l : List Bool) (hx : (misses l).1 ≤ 0) :
    (l.count false : ℤ)^2 ≤ 2*spread l := by
  have he := (misses_spec l).1
  unfold spread
  generalize misses l = v at *
  obtain ⟨x,y,z⟩ := v
  dsimp only at hx he ⊢
  have hi : (l.count false : ℤ)^2 ≤ ((l.count false : ℤ)-3*x)^2 :=
    pow_le_pow_left₀ (by omega) (by omega) 2
  apply hi.trans
  rw [← he]
  nlinarith [sq_nonneg (y-z)]


theorem combined_spread (l : List Bool) (hx : (misses l).1 ≤ (badPairs l : ℤ)) :
    4*(l.count false : ℤ) ≤ spread l + 12*badPairs l + 8 := by
  have he := (misses_spec l).1
  unfold spread
  generalize misses l = v at *
  obtain ⟨x,y,z⟩ := v
  dsimp only at hx he ⊢
  rw [← he]
  nlinarith [sq_nonneg (y-z),sq_nonneg (y+z-2*x-4)]

theorem Square.gap_five_bound {n : ℕ} {r : List Bool} (h : Square (gapWord n r))
    (hn : n % 6 = 5) : let l := gapWord n r
    l.length + 3*l.count false ≤ (l.count false)^2 + 4 := by
  let l := gapWord n r
  have hh : (l.length : ℤ) + 3*l.count false ≤ (l.count false : ℤ)^2 + 4 := by
    unfold l
    linarith only [h.pair_identity,combined_spread _ (gap_five_misses hn r)]
  exact_mod_cast hh

theorem Square.gap_two_bound {n : ℕ} {r : List Bool} (h : Square (gapWord n r))
    (hn : n % 6 = 2) : let l := gapWord n r
    l.length + l.count false + 6 ≤ (l.count false)^2 := by
  let l := gapWord n r
  have hk : 1 ≤ (badPairs l : ℤ) := by unfold l; rw [gap_two hn]; omega
  have hd : 0 ≤ spread l := by
    unfold spread
    obtain ⟨x,y,z⟩ := misses l
    dsimp only
    positivity
  have hh : (l.length : ℤ) + l.count false + 6 ≤ (l.count false : ℤ)^2 := by
    linarith only [h.pair_identity,hd,hk]
  exact_mod_cast hh

theorem Square.improved {l : List Bool} (h : Square l) (hc : 5 ≤ l.count false) :
    l.length + l.count false + 6 ≤ (l.count false)^2 := by
  obtain ⟨n,r,hn,hr⟩ := h.required_p (by omega)
  have he := h.rotate hr
  rw [hr.perm.length_eq,hr.perm.count_eq false]
  rw [hr.perm.count_eq false] at hc
  rcases (show n % 6 = 2 ∨ n % 6 = 5 by omega) with ht|ht
  · exact he.gap_two_bound ht
  · have hb := he.gap_five_bound ht
    dsimp only at hb
    omega

end
end Burau4.Compass

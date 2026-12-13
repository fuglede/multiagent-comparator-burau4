import Proofs.CompassCuspClip

/-! Arbitrary independent long runs give nonzero entries. The fixed part of the word and the number of slots control the cutoff. -/
namespace Burau4.Compass.Cusp
open Polynomial Matrix
noncomputable section


open Ray (Cmd width word)

def apart (l : List Cmd) := reduced (axes l) ∧ axes l ≠ []

variable {l : List Cmd} {n : ℕ}

theorem clip_live {l : List Cmd} (h : apart l) (i j : Fin 3) : spec (clip l) i j ≠ 0 := by
  obtain ⟨c,hc⟩ := top_clip l
  have hn := top_ne h.1 h.2 (Ray.word 0 l) i j
  intro hz
  rw [hc,Matrix.smul_apply,hz,smul_zero] at hn
  contradiction

theorem apart.clip_ne (hr : apart l) (i j : Fin 3) : clip l i j ≠ 0 := by
  intro hz
  apply clip_live hr i j
  change ev _ = _
  rw [hz,map_zero]

theorem clip_small {f g : ℤ[X]} (hd : f.natDegree < n)
    (ht : X^n ∣ g - f) (hg : X^n ∣ g) : f = 0 := by
  have hf := (dvd_sub_right hg).mp ht
  by_contra hn
  have he := natDegree_le_of_dvd hf hn
  rw [natDegree_X_pow] at he
  omega

theorem clip_stable (h : large n l) {i j : Fin 3} (k : ℕ) (hk : k ≤ n)
    (he : X^k ∣ pencil (expand l) i j) : X^k ∣ clip l i j := by
  obtain ⟨c,hc⟩ := cut h
  have hh := dvd_trans (pow_dvd_pow X hk) (hc.entry i j)
  rw [Matrix.smul_apply,smul_eq_mul] at hh
  exact (dvd_sub_right (dvd_mul_of_dvd_right he c)).mp hh

theorem entry_limit (hr : apart l) (h : large n l) (hw : width l < n) (i j : Fin 3) :
    ¬ X^n ∣ pencil (expand l) i j := by
  intro ht
  have hh := natDegree_le_of_dvd (clip_stable h n le_rfl ht) (hr.clip_ne i j)
  rw [natDegree_X_pow] at hh
  exact hw.not_ge (hh.trans (clip_degree _ _ _))

theorem independent (hr : apart l) (h : large (width l + 1) l) : Ray.Full (pencil (expand l)) := by
  intro i j he
  exact entry_limit hr h (by omega) i j (by rw [he]; exact dvd_zero _)

theorem clip_append (l r : List Cmd) : clip (l++r) = clip l * clip r := by
  induction l with
  | nil => simp [clip]
  | cons c l ih => cases c <;> simp only [List.cons_append,clip,ih,mul_assoc]

theorem large_append (hl : large n l) {r : List Cmd} (hr : large n r) : large n (l++r) := by
  intro d m hm
  exact (List.mem_append.mp hm).elim (hl d m) (hr d m)

theorem expand_append (l r : List Cmd) : expand (l++r) = expand l ++ expand r := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    unfold expand at *
    cases c <;> simp only [List.cons_append,Ray.shortWord,ih,List.append_assoc]

theorem no_square (hr : apart (l++l)) (h : large (2*width l + 1) l) : ¬ Square (expand l) := by
  intro hs
  have he := independent hr (by rw [Ray.width_append,← two_mul]; exact large_append h h)
  apply he 0 1
  rw [expand_append,pencil_append,← pow_two,hs.eq]
  simp [scalar]

end
end Burau4.Compass.Cusp

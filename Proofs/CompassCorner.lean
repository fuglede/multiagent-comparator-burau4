import Proofs.CompassLoop

/-! Faithfulness is equivalent to nonvanishing of just one polynomial
per binary word. The only test is the upper left entry. -/
namespace Burau4.Compass
open ReflectionWords TurnCollection Polynomial
noncomputable section

theorem loop_candidate {l : List Bool} (h : pencil l 0 0 = 0) : Candidate (loop l) :=
  candidate ((loop_square_iff l).mpr h) (by rw [loop_length]; omega) (by rw [loop_length]; omega)

theorem corner_ne (hf : Faithful) (l : List Bool) : pencil l 0 0 ≠ 0 :=
  fun h => faithful_iff_candidates.mp hf _ (loop_candidate h) ((loop_square_iff l).mpr h).eq

theorem corner_count {l : List Bool} (h : pencil l 0 0 = 0) (i : Color) :
    8 ≤ (route (some true) l).count i * 2 +
      (if target l = i then 1 else 0) + (if i = some true then 0 else 1) := by
  have he := (power_iff (some true) (loop_closed l) 2).mpr ((loop_square_iff l).mpr h).eq
  obtain ⟨hr,_,hcy⟩ := List.isChain_append.mp (route_chain (some true) (loop l))
  have hh : (route (some true) (loop l)).head? = [finish (some true) (loop l)].head? := by
    rw [loop_route,(closed_iff _ _).mp (loop_closed l)]
    cases l <;> rfl
  have hc := odd_square_count _ hr (by rw [hh]; exact hcy)
    (by rw [route_length,loop_length]; omega) he i
  rw [loop_route,palindrome] at hc
  generalize target l = j at hc ⊢
  rcases i with _|(_|_) <;> rcases j with _|(_|_) <;> simp at hc ⊢ <;> omega

theorem corner_length {l : List Bool} (h : pencil l 0 0 = 0) : 11 ≤ l.length := by
  have ht := corner_count h (some true)
  have hu := corner_count h (some false)
  have hs := corner_count h none
  have total (L : List Color) :
      L.count none + L.count (some false) + L.count (some true) = L.length := by
    induction L with
    | nil => rfl
    | cons i L ih => rcases i with _|(_|_) <;> simp <;> omega
  have hh := total (route (some true) l)
  rw [route_length] at hh
  generalize target l = j at ht hu hs
  rcases j with _|(_|_) <;> simp at ht hu hs <;> omega

theorem corner_zero_of_scalar {l : List Bool} {d : Bool} {a : ℕ}
    (h : pencil (l++[d]) = scalar a) : pencil l 0 0 = 0 := by
  rw [pencil_append,pencil_cons,show pencil [] = 1 from rfl,mul_one] at h
  cases d
  · have he := congrArg (fun Z : PM => Z 0 1) h
    simpa [scalar,step,Matrix.mul_apply,Fin.sum_univ_three] using he
  · have he := congrArg (fun Z : PM => Z 0 2) h
    simpa [scalar,step,Matrix.mul_apply,Fin.sum_univ_three] using he

theorem faithful_iff_corner :
    Faithful ↔ ∀ l : List Bool, pencil l 0 0 ≠ 0 := by
  refine ⟨corner_ne,fun h => faithful_iff_binary.mpr ?_⟩
  intro l _ hl _ he
  induction l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l d =>
    apply h ((l++[d])++l)
    apply corner_zero_of_scalar (d := d) (a := high (l++[d]) * 2)
    rw [List.append_assoc (l++[d]),pencil_append,← pow_two,he]

end
end Burau4.Compass

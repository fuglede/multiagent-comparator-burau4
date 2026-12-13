import Proofs.CompassPalindrome

/-! A single orbit of polynomial triples suffices for faithfulness.
A projective return to the initial point is a certificate of a kernel. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def column (l : List Bool) : Fin 3 → ℤ[X] := fun i => pencil l i 0

def embedCol (v : Fin 3 → ℤ[X]) : M := fun i j => if j = 0 then incl (v i) else 0

private theorem embed_smul (a : ℤ[X]) (v : Fin 3 → ℤ[X]) :
    embedCol (a • v) = incl a • embedCol v := by
  apply Matrix.ext
  intro i j
  by_cases h : j = 0 <;> simp [h,embedCol]

private theorem column_pick (l : List Bool) : embedCol (column l) = liftP (pencil l) * pick := by
  change _ = (pencil l).map incl * pick
  apply Matrix.ext
  intro i j
  fin_cases j <;> simp [embedCol,column,pick,Matrix.mul_apply,Fin.sum_univ_three]

theorem column_ray (l : List Bool) :
    frame (some true) * embedCol (column l) = u^(asc (some true) l) • ray l := by
  rw [column_pick,← mul_assoc,← transfer,smul_mul_assoc,mul_assoc]
  rfl

theorem column_inj (hf : Faithful) {l r : List Bool} {a b : ℤ[X]}
    (ha : a ≠ 0) (hb : b ≠ 0) (he : a • column l = b • column r) : l = r := by
  have hh := congrArg (fun v => frame (some true) * embedCol v) he
  rw [embed_smul,embed_smul,mul_smul_comm,mul_smul_comm,column_ray,column_ray,
    ← mul_smul,← mul_smul] at hh
  have hn {p : ℤ[X]} (hp : p ≠ 0) (n : ℕ) : incl p * u^n ≠ 0 :=
    mul_ne_zero (fun e => hp (incl_injective (e.trans (map_zero incl).symm)))
      (pow_ne_zero _ (left_ne_zero_of_mul_eq_one uz))
  exact mirror_injective hf (mirror_eq (hn ha _) (hn hb _) hh)

private theorem col_ne (l : List Bool) : column l ≠ 0 := by
  intro h
  have he : pencil l * (pick : PM) = 0 := by
    apply Matrix.ext
    intro i j
    have hh : pencil l i 0 = 0 := congrFun h i
    fin_cases j <;> simp [pick,Matrix.mul_apply,Fin.sum_univ_three,hh]
  have e := congrArg (fun Z => (pencil l).adjugate * Z) he
  simp only [← mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,one_mul,mul_zero] at e
  have hp := smul_right_injective PM (det_ne l)
  have hz : (pick : PM) = 0 := hp (e.trans (smul_zero _).symm)
  exact one_ne_zero (show (1 : ℤ[X]) = 0 from congrArg (fun Z : PM => Z 0 0) hz)

theorem faithful_iff_return :
    Faithful ↔ ∀ l : List Bool, l ≠ [] → column l 1 ≠ 0 ∨ column l 2 ≠ 0 := by
  constructor
  · intro hf l hn
    by_contra! h
    have h0 : column l 0 ≠ 0 := by
      intro hz
      apply col_ne l
      funext i
      fin_cases i <;> simp [hz,h]
    apply hn
    apply column_inj hf (a := 1) one_ne_zero h0
    funext i
    have e : column [] = ![1,0,0] := by funext j; fin_cases j <;> simp [column,pencil]
    rw [e]
    fin_cases i <;> simp [h]
  · intro h
    apply faithful_iff_binary.mpr
    intro l _ hl _ he
    have hn : l ++ l ≠ [] := by intro e; have := congrArg List.length e; rw [List.length_append,List.length_nil] at this; omega
    have hh := h _ hn
    simp [column,pencil_append,← pow_two,he,scalar] at hh

end
end Burau4.Compass

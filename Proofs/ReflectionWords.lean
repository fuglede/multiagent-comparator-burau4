import Proofs.HalfTurnTrace
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Recover a nontrivial integral kernel braid from a reduced reflection word. -/
namespace Burau4.ReflectionWords

open NormalizedReflectionFrame
open FreeGroup (mk of)

abbrev Color := Option Bool

private def letter : Color → F
  | none => 1
  | some false => of false
  | some true => (of true)⁻¹

/-- The reflection matrices for the swap and the two generator-related swaps. -/
noncomputable def reflection (c : Color) : Mˣ := odd (letter c)

/-- Multiply the reflection matrices in list order. -/
noncomputable def eval (L : List Color) : Mˣ := (L.map reflection).prod

private def signed (g p : Bool) : Bool := if g then !p else p

private def translate (p : Bool) : List Color → List (Bool × Bool)
  | [] => []
  | none :: L => translate (!p) L
  | some g :: L => (g, signed g p) :: translate (!p) L

private theorem mk_cons (x : Bool × Bool) (L : List (Bool × Bool)) :
    (mk (x :: L) : F) = mk [x] * mk L :=
  (FreeGroup.mul_mk (L₁ := [x]) (L₂ := L)).symm

private theorem invert_single (g p : Bool) :
    invertGenerators (mk [(g,p)]) = mk [(g,!p)] := by
  have hi : invertGenerators (of g) = (of g)⁻¹ := FreeGroup.lift_apply_of
  cases p
  · have h : (mk [(g,false)] : F) = (of g)⁻¹ := by
      rw [FreeGroup.of, FreeGroup.inv_mk]
      rfl
    rw [h, map_inv, hi]
    rfl
  · change invertGenerators (of g) = mk [(g,false)]
    rw [hi, FreeGroup.of, FreeGroup.inv_mk]
    rfl

private theorem translate_flip (L : List Color) (p : Bool) :
    (mk (translate (!p) L) : F) = invertGenerators (mk (translate p L)) := by
  induction L generalizing p with
  | nil => exact (map_one invertGenerators).symm
  | cons c L ih =>
    cases c with
    | none => exact ih (!p)
    | some g =>
      simp only [translate, Bool.not_not]
      rw [mk_cons (g,signed g (!p)), mk_cons (g,signed g p),
        map_mul, invert_single, ← ih (!p), Bool.not_not]
      cases g <;> simp [signed]

private theorem translate_cons_true (c : Color) (L : List Color) :
    (mk (translate true (c :: L)) : F) =
      letter c * invertGenerators (mk (translate true L)) := by
  rw [← translate_flip L true]
  cases c with
  | none => simp [translate, letter]
  | some g =>
    cases g
    · exact mk_cons (false,true) (translate false L)
    · rw [show translate true (some true :: L) = (true,false) :: translate false L from rfl,
        mk_cons (true,false), letter, FreeGroup.of, FreeGroup.inv_mk]
      rfl

private theorem swap_folded (x : F) :
    swap * folded x = folded (invertGenerators x) * swap := by
  rw [folded_invert, mul_assoc (swap*folded x), swap_square, mul_one]

@[simp] theorem reflection_none : reflection none = swap := by
  simp [reflection, odd, letter]

theorem reflection_a : reflection (some false) = folded (of false) * swap := rfl

theorem reflection_b : reflection (some true) = swap * folded (of true) := by
  symm
  simpa only [reflection, letter, odd, show invertGenerators (of true) = (of true)⁻¹
      from FreeGroup.lift_apply_of] using swap_folded (of true)

/-- All three letter matrices are involutions. -/
theorem reflection_square (c : Color) : reflection c ^ 2 = 1 := by
  have h : invertGenerators (letter c) = (letter c)⁻¹ := by
    cases c with
    | none => simp [letter]
    | some i => cases i <;> simp [letter, invertGenerators, FreeGroup.lift_apply_of]
  rw [reflection, ← folded_half_turn, h, mul_inv_cancel, map_one]

private theorem eval_decode (L : List Color) :
    eval L = folded (mk (translate true L)) * (if L.length % 2 = 1 then swap else 1) := by
  induction L with
  | nil => simp [eval, translate, show (mk [] : F) = 1 from rfl]
  | cons c L ih =>
    have hs : swap * (if L.length % 2 = 1 then swap else 1) =
        (if (c :: L).length % 2 = 1 then swap else 1) := by
      by_cases h : L.length % 2 = 1
      · have hn : (L.length + 1) % 2 ≠ 1 := by omega
        simp [h, hn, swap_square]
      · have hn : (L.length + 1) % 2 = 1 := by omega
        simp [h, hn]
    have he : eval (c :: L) = reflection c * eval L := rfl
    rw [he, ih, reflection, odd, translate_cons_true, map_mul]
    rw [mul_assoc (folded _), ← mul_assoc swap, swap_folded, mul_assoc, hs, mul_assoc]

private theorem translate_reduced {L : List Color} (hL : L.IsChain (· ≠ ·)) (p : Bool) :
    FreeGroup.IsReduced (translate p L) := by
  induction L generalizing p with
  | nil => exact FreeGroup.IsReduced.nil
  | cons c L ih =>
    have ht := ih hL.tail (!p)
    cases c with
    | none => exact ht
    | some g =>
      cases L with
      | nil => exact FreeGroup.IsReduced.singleton
      | cons d ds =>
        have hcd := (List.isChain_cons_cons.mp hL).1
        cases d with
        | some h =>
          apply FreeGroup.isReduced_cons_cons.mpr
          refine ⟨?_, ht⟩
          intro eq
          exact (hcd (congrArg some eq)).elim
        | none =>
          cases ds with
          | nil => exact FreeGroup.IsReduced.singleton
          | cons e es =>
            have hde := (List.isChain_cons_cons.mp hL.tail).1
            cases e with
            | none => exact (hde rfl).elim
            | some z =>
              apply FreeGroup.isReduced_cons_cons.mpr
              refine ⟨?_, ht⟩
              intro eq
              change g = z at eq
              subst z
              simp

private theorem translate_nonempty {L : List Color} (hL : L.IsChain (· ≠ ·))
    (hlen : 2 ≤ L.length) (p : Bool) : translate p L ≠ [] := by
  cases L with
  | nil => simp at hlen
  | cons c L =>
    cases c with
    | some _ => simp [translate]
    | none =>
      cases L with
      | nil => simp at hlen
      | cons d ds =>
        have hd := (List.isChain_cons_cons.mp hL).1
        cases d with
        | none => exact (hd rfl).elim
        | some _ => simp [translate]

/-- The free folding word encoded by the square of a reflection list. -/
def decodedSquare (L : List Color) : F := mk (translate true (L ++ L))

/-- A cyclically reduced reflection list with at least two letters decodes
to a nontrivial free folding word on squaring. -/
theorem decodedSquare_ne_one (L : List Color)
    (hL : L.IsChain (· ≠ ·))
    (hcyc : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b)
    (hlen : 2 ≤ L.length) : decodedSquare L ≠ 1 := by
  have hchain : (L ++ L).IsChain (· ≠ ·) := List.isChain_append.mpr ⟨hL, hL, hcyc⟩
  intro h
  have e := congrArg FreeGroup.toWord h
  change (mk (translate true (L ++ L)) : F).toWord = (1 : F).toWord at e
  rw [FreeGroup.toWord_mk, (translate_reduced hchain true).reduce_eq, FreeGroup.toWord_one] at e
  exact translate_nonempty hchain (by simp [List.length_append]; omega) true e

/-- Decoding the reflection square commutes with normalized matrix evaluation. -/
theorem decodedSquare_eval (L : List Color) :
    folded (decodedSquare L) = eval L ^ 2 := by
  have ev : eval (L ++ L) = eval L ^ 2 := by
    simp [eval, pow_two]
  have hpar : (L.length + L.length) % 2 ≠ 1 := by omega
  simpa [decodedSquare, hpar] using (eval_decode (L ++ L)).symm.trans ev

/-- A cyclically reduced reflection list with at least two letters whose
matrix squares to identity gives a witness for the integral unfaithful target. -/
theorem unfaithful_of_reflection_square (L : List Color)
    (hL : L.IsChain (· ≠ ·))
    (hcyc : ∀ a ∈ L.getLast?, ∀ b ∈ L.head?, a ≠ b)
    (hlen : 2 ≤ L.length) (he : eval L ^ 2 = 1) :
    ∃ b : Braid, b ≠ 1 ∧ rho b = 1 := by
  have hn := decodedSquare_ne_one L hL hcyc hlen
  have hw := (decodedSquare_eval L).trans he
  refine ⟨foldFree (decodedSquare L), ?_, (rho_eq_one_iff _).2 hw⟩
  intro e
  exact hn (foldFree_injective (e.trans (map_one foldFree).symm))

/-- For an odd reflection list, a checked Laurent trace of one certifies
that the integral matrix of its square is the identity. -/
theorem square_eq_one_of_odd_trace (L : List Color) (hodd : L.length % 2 = 1)
    (ht : (eval L).val.trace = 1) : eval L ^ 2 = 1 := by
  have he : eval L = odd (mk (translate true L)) := by
    simp [eval_decode, hodd, odd]
  rw [he] at ht ⊢
  rw [← folded_half_turn, ← rho_eq_one_iff]
  exact (HalfTurnTrace.trace_iff_kernel _).mp ht

end Burau4.ReflectionWords

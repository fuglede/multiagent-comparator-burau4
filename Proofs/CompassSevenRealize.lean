import Proofs.CompassSevenTranslate

/-! Every pair of integer lists can be realized using a common translation. -/
namespace Burau4.Compass.Seven
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Heights

theorem gap (n : ℕ) (i : ℤ) (w : List Bool) :
    indices i (List.replicate n false ++ w) = indices (i+n) w ∧
    rest i (List.replicate n false ++ w) = rest (i+n) w := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,indices,rest,Nat.cast_succ,
      show i + (n + 1) = i+1+(n : ℤ) by omega]
    exact ih _

theorem realize {p : List ℤ} (h : ∀ a ∈ p, 0 ≤ a) {i : ℤ} (hi : i ≤ 0) :
    indices i (Seven.recover i p 0) = p ∧ rest i (Seven.recover i p 0) = 0 := by
  induction p generalizing i with
  | nil =>
    have := gap (0-i).toNat i []
    rw [Int.toNat_of_nonneg (by omega),show i+(0-i) = 0 by omega,List.append_nil] at this
    exact this
  | cons a p ih =>
    have ha := h a (by simp)
    have hh := ih (fun b hb => h b (by simp [hb])) (i := -a) (by omega)
    rw [Seven.recover,(gap _ _ _).1,(gap _ _ _).2,Int.toNat_of_nonneg (by omega),
      show i+(a-i) = a by omega,indices,rest,hh.1,hh.2]
    exact ⟨rfl,rfl⟩

def spell (p : List ℤ) := (Seven.recover 0 p 0).reverse

theorem realize_eq {p : List ℤ} (h : ∀ a ∈ p, 0 ≤ a) :
    (positive (spell p))⁻¹ = pathM p := by
  have hh := realize h (i := 0) le_rfl
  have he := record (Seven.recover 0 p 0) 0
  rw [hh.1,hh.2,zpow_zero,mul_one,one_mul] at he
  exact he

theorem realize_injective {p q : List ℤ} (hp : ∀ a ∈ p, 0 ≤ a) (hq : ∀ a ∈ q, 0 ≤ a)
    (h : spell p = spell q) : p = q := by
  have he := List.reverse_inj.mp h
  exact (realize hp (i := 0) le_rfl).1.symm.trans
    ((congrArg (indices 0) he).trans (realize hq (i := 0) le_rfl).1)

theorem shift_both (p q : List ℤ) :
    ∃ k : ℤ, (∀ a ∈ p.map (·+k), 0 ≤ a) ∧ (∀ a ∈ q.map (·+k), 0 ≤ a) := by
  have hh (l : List ℤ) : ∃ k : ℤ, ∀ a ∈ l, 0 ≤ a+k := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a l ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨max (-a) k,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hs
      · omega
      · have := hk b hs
        omega
  obtain ⟨k,hk⟩ := hh (p++q)
  simp only [List.mem_append,or_imp,forall_and] at hk
  exact ⟨k,by simpa using hk⟩


theorem free_iff_strings : Function.Injective positive ↔ Function.Injective pathM := by
  constructor
  · intro hf p q he
    obtain ⟨k,hp,hq⟩ := shift_both p q
    have hh := translate he k
    rw [← realize_eq hp,← realize_eq hq,inv_inj] at hh
    have hg := congrArg (List.map (· - k)) (realize_injective hp hq (hf hh))
    simpa [List.map_map,Function.comp_def] using hg
  · intro hf v w he
    have hh : product v.reverse = product w.reverse := by simp [product,he]
    obtain ⟨hp,hr⟩ := signature.mp hh
    have hu := recover_indices v.reverse 0
    rw [hf hp,hr,recover_indices] at hu
    exact List.reverse_inj.mp hu.symm
end
end Burau4.Compass.Seven

import Proofs.CompassSplitBudget

/-! A larger root can be recognized by a single equality of shifted
coefficient polynomials. This describes the preferred split without
quantifying over words satisfying the square relation. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def Preferred (l r : List Bool) (i j : ℕ) : Prop :=
  budget l r = i+j ∧ i ∈ options l r ∧
  ∀ a ∈ options l r, i < a → a ≤ budget l r →
    mixed r l * scale6 (budget l r) ≠ mixed l r * (scale6 i * scale6 a)

variable {l r : List Bool} {i j a b : ℕ}

theorem SplitEquation.other {s : ℕ} {u v : ℤ[X]} (hu : SplitEquation l r s u) (hn : u ≠ 0)
    (he : mixed r l * scale6 s = mixed l r * (u*v)) : SplitEquation l r s v := by
  unfold SplitEquation at *
  apply mul_left_cancel₀ hn
  linear_combination v * hu + (u-v) * he

theorem Square.preferred_or_larger (h : Square (splitWord l r i j))
    (ho : (splitWord l r i j).length % 2 = 1) :
    Preferred l r i j ∨ ∃ a b, i < a ∧ i+j = a+b ∧ Square (splitWord l r a b) := by
  rcases h.split_options ho with hi|⟨hj,_,hg⟩
  · have hc := (split_closed _ _ _ _).mp h.closed
    have hh := (split_odd _ _ _ _).mp ho
    by_cases hp : Preferred l r i j
    · exact .inl hp
    right
    unfold Preferred at hp
    rw [h.budget_eq] at hp
    simp only [hi,true_and] at hp
    push Not at hp
    obtain ⟨a,_,ha,hb,he⟩ := hp
    refine ⟨a,i+j-a,ha,by omega,?_⟩
    rw [split_iff hc hh,show a+(i+j-a) = i+j by omega]
    exact ((split_iff hc hh _ _).mp h).other (scale6_ne _) he
  · exact .inr ⟨i+j,0,by omega,rfl,hg⟩

private theorem Preferred.not_lt (hi : Preferred l r i j) (ha : Preferred l r a b)
    (h : Square (splitWord l r i j)) (g : Square (splitWord l r a b))
    (ho : (l++r).length % 2 = 1) : ¬ i < a := by
  intro hlt
  have hc := (split_closed _ _ _ _).mp h.closed
  have he := (split_iff hc ho _ _).mp h
  have hf := (split_iff hc ho _ _).mp g
  rw [← hi.1] at he
  rw [← ha.1] at hf
  exact hi.2.2 a ha.2.1 hlt (by rw [ha.1]; omega)
    (he.product hf (scale6_inj.ne hlt.ne))

theorem preferred_unique (hi : Preferred l r i j) (ha : Preferred l r a b)
    (h : Square (splitWord l r i j)) (g : Square (splitWord l r a b))
    (ho : (l++r).length % 2 = 1) : i = a ∧ j = b := by
  have := hi.not_lt ha h g ho
  have := ha.not_lt hi g h ho
  have := hi.1
  have := ha.1
  omega

end
end Burau4.Compass

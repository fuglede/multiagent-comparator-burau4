import Proofs.CompassCrossOptions

/-! A shortest odd solution cannot use the larger root in a pair of
opposite slots. A product-of-roots test detects such a split. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def FirstRoot (A B H : ℤ[X]) (k : ℕ) : Prop :=
  k ∈ crossOptions A B H ∧
  ∀ t < k, B ≠ A * (tripleScale k * tripleScale t)

variable {A B H : ℤ[X]} {i k : ℕ}

theorem Root.other (h : Root A B H k)
    (he : B = A * (tripleScale k * tripleScale i)) : Root A B H i := by
  apply mul_left_cancel₀ (tripleScale_ne k)
  unfold Root at *
  linear_combination tripleScale i * h + (tripleScale k - tripleScale i) * he

theorem Root.product (h : Root A B H k) (g : Root A B H i) (hne : k ≠ i) :
    B = A * (tripleScale k * tripleScale i) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (triple_inj.ne hne))
  unfold Root at *
  linear_combination tripleScale k * g - tripleScale i * h

theorem FirstRoot.unique (h : Root A B H k) (g : Root A B H i)
    (hk : FirstRoot A B H k) (hi : FirstRoot A B H i) : k = i := by
  rcases lt_trichotomy k i with he|he|he
  · exact (hi.2 k he (g.product h he.ne')).elim
  · exact he
  · exact (hk.2 i he (h.product g he.ne')).elim

theorem Root.first (h : Root A B H k) (hm : ∀ i < k, ¬ Root A B H i) :
    FirstRoot A B H k :=
  ⟨h.choices.resolve_right (fun g => hm 0 g.1 g.2),fun i hi he => hm i hi (h.other he)⟩

def Shortest (w : List Bool) : Prop :=
  ∀ u : List Bool, Square u → u.length % 2 = 1 → w.length ≤ u.length

def CrossTests (w : List Bool) : Prop :=
  ∀ v, w ~r v → ∀ l r k, v = together l r k →
    FirstRoot (top l r) (bottom l r) (centerTerm l r) k

theorem Shortest.cross {w : List Bool} (hm : Shortest w)
    (hw : Square w) (ho : w.length % 2 = 1) : CrossTests w := by
  rintro v hv l r k rfl
  have he := hv.perm.length_eq
  have hh := hw.rotate hv
  obtain ⟨hl,hc,_⟩ := together_data l r k
  have hf := hc.mp hh.closed
  have ht : (l++r).length % 2 = 1 := by omega
  apply ((together_iff hf ht k).mp hh).first
  intro i hi hg
  have hn := (together_data l r i).1
  have := hm _ ((together_iff hf ht i).mpr hg) (by omega)
  omega

theorem odd_length {w : List Bool} (h : Square w) (ho : w.length % 2 = 1) : 3 ≤ w.length := by
  have hp := h.nonempty
  have hc := h.closed
  have hh := counts w
  have hg := List.count_pos_iff.mpr h.defect.has_false
  unfold Closed at hc
  omega

end
end Burau4.Compass

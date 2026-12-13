import Proofs.CompassShortest

/-! Recover both opposite run lengths from their fixed contexts.
The difference is read from the integer scan. Factoring off that
difference leaves a one-variable quadratic. -/
namespace Burau4.Compass
noncomputable section

def excess (l r : List Bool) : ℤ :=
  ((scanMoment (l++r)).2.2.2 - high (l++r) - 1) / 4

def offsetP (l r : List Bool) := extra (excess l r).toNat ++ l
def offsetQ (l r : List Bool) := List.replicate (6*(-excess l r).toNat) false ++ r

def common (l r : List Bool) : Finset ℕ :=
  let u := offsetP l r
  let v := offsetQ l r
  crossOptions (top u v) (bottom u v) (centerTerm u v)

theorem common_size (l r : List Bool) : (common l r).card ≤ 2 := cross_size _ _ _

variable {l r : List Bool} {i j : ℕ}

theorem Square.excess_eq (h : Square (crossWord l r i j)) :
    excess l r = (i : ℤ) - j := by
  have he := h.cross_difference
  rw [excess,scanMoment_spec]
  dsimp only
  omega

theorem Square.align (h : Square (crossWord l r i j)) :
    crossWord l r i j = together (offsetP l r) (offsetQ l r) (2*min i j) := by
  unfold crossWord together offsetP offsetQ extra
  rw [h.excess_eq]
  simp only [← List.append_assoc,List.replicate_append_replicate]
  rw [show 3*(2*min i j) + 6*((i : ℤ)-j).toNat = 6*i by omega]
  simp only [List.append_assoc]
  rw [show 3*(2*min i j)+6*(-((i : ℤ)-j)).toNat = 6*j by omega]

theorem CrossTests.selected {u v : List Bool} {k : ℕ}
    (ht : CrossTests (together u v k)) :
    FirstRoot (top u v) (bottom u v) (centerTerm u v) k :=
  ht _ (List.IsRotated.refl _) u v k rfl

theorem CrossTests.recover (ht : CrossTests (crossWord l r i j))
    (h : Square (crossWord l r i j)) : 2*min i j ∈ common l r := by
  rw [h.align] at ht
  exact ht.selected.1

theorem cross_unique {a b : ℕ} (ht : CrossTests (crossWord l r i j))
    (hu : CrossTests (crossWord l r a b)) (h : Square (crossWord l r i j))
    (g : Square (crossWord l r a b)) (ho : (crossWord l r i j).length % 2 = 1) :
    i = a ∧ j = b := by
  have he := h.excess_eq
  have hf := g.excess_eq
  have hx := h.align
  have hy := g.align
  rw [hx] at ht h ho
  rw [hy] at hu g
  obtain ⟨hl,hc,_⟩ := together_data (offsetP l r) (offsetQ l r) (2*min i j)
  have heq := together_iff (hc.mp h.closed) (by omega)
  have := FirstRoot.unique ((heq _).mp h) ((heq _).mp g) ht.selected hu.selected
  omega

end
end Burau4.Compass

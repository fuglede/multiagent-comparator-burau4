import Proofs.CompassBandShear

/-! Read labels relative to any integral line through the height diagram. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open NormalizedReflectionFrame

def slide (m : ℤ) : ℤ → Walk → Walk
  | _, [] => []
  | r, (s,true)::l => (s-r,true) :: slide m (r+m) l
  | r, (s,false)::l => (s-(r-m),false) :: slide m (r-m) l

theorem label_height (w : Walk) : heightSum (label w) = heightSum w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p <;> rw [label,heightSum,heightSum,ih]

theorem slide_eq (m r : ℤ) (w : Walk) :
    axisGen^r * shear m (plain w) = plain (slide m r w) * axisGen^(r+m*heightSum w) := by
  induction w generalizing r with
  | nil => simp [plain,slide,heightSum]
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · rw [plain,map_mul,map_mul,map_mul,map_zpow,map_zpow,shear_a,shear_b,
        slide,plain,heightSum,show r+m*(heightSum w-1) = r-m+m*heightSum w by ring,
        mul_assoc _ (plain _),← ih]
      rw [show -(i-(r-m)) = r + -i + -m by omega]
      simp only [zpow_sub axisGen i,zpow_add,mul_assoc,inv_mul_cancel_left]
    · rw [plain,map_mul,map_mul,map_mul,map_zpow,map_zpow,map_inv,shear_a,shear_b,
        mul_inv_rev,← zpow_neg,neg_neg,slide,plain,heightSum,
        show r+m*(heightSum w+1) = r+m+m*heightSum w by ring,
        mul_assoc _ (plain _),← ih]
      rw [show -(i-r) = r + -i by omega,zpow_add axisGen r (-i)]
      rw [show i - r = m + i - (r+m) by omega,zpow_sub,zpow_add axisGen m i]
      simp only [mul_assoc,inv_mul_cancel_left]

def shiftWord (m r : ℤ) (w : Walk) := exchange (plain (slide m r (label w)))

theorem shiftWord_eq {w : Walk} (h : run w = 1) (m r : ℤ) :
    shiftWord m r w =
    exchange (axisGen^r * shear m (Signal.embed (FreeGroup.mk w)) * (axisGen^r)⁻¹) := by
  obtain ⟨hn,hc⟩ := closed h
  rw [shiftWord,plain_eq,hc,show start.a = 0 by rfl,mul_zero,zpow_zero,one_mul,
    slide_eq,label_height,hn,mul_zero,add_zero,mul_inv_cancel_right]

theorem shifted_kernel {w : Walk} (hn : w ≠ []) (hr : FreeGroup.IsReduced w)
    (h : run w = 1) (m r : ℤ) :
    shiftWord m r w ≠ 1 ∧ rho (foldFree (shiftWord m r w)) = 1 := by
  obtain ⟨a,b⟩ := decode_walk w hn hr h
  have he : Signal.embed (FreeGroup.mk w) ≠ 1 := by
    intro he
    exact a (by rw [braid,MonoidHom.comp_apply,he,map_one])
  rw [shiftWord_eq h]
  constructor
  · intro hx
    have hg := exchange_injective (hx.trans (map_one exchange).symm)
    rw [mul_inv_eq_one,mul_eq_left] at hg
    exact he (shear_injective m (hg.trans (map_one _).symm))
  · apply (Nielsen.reword_ker [.swapBasis] _).mpr
    rw [map_mul,map_inv,map_mul,map_mul,map_mul,map_inv,(shear_kernel m _).mpr b,
      mul_one,mul_inv_cancel]

end
end Burau4.Compass.Signal.Band

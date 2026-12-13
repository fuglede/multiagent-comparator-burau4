import Proofs.CompassFlankCorner

/-! A width obstruction uniform in the line exponent and in both endpoint signs. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def SameTop (k : ℤ) (f : R) := ∃ i a : ℤ, Top f i a (ratio k)
def Same (k : ℤ) (f : R) := SameTop k f ∧ SameTop (-k) (invert f)

theorem Same.shift {k : ℤ} {f : R} (h : Same k f) (n : ℤ) : Same k (T n*f) := by
  obtain ⟨⟨_,_,a⟩,_,_,b⟩ := h
  rw [Same,map_mul,invert_T]
  exact ⟨⟨_,_,by simpa only [zero_add] using (top_T n).mul a⟩,_,_,
    by simpa only [zero_add] using (top_T (-n)).mul b⟩

theorem Same.neg {k : ℤ} {f : R} (h : Same k f) : Same k (-f) := by
  obtain ⟨⟨_,_,a⟩,_,_,b⟩ := h
  rw [Same,map_neg]
  exact ⟨⟨_,_,a.neg⟩,_,_,b.neg⟩

theorem same_corner {k : ℤ} (h : k≠0) : Same k (corner k) ∧ Same k (corner (-k)) := by
  obtain ⟨_,a⟩ := corner_top h
  obtain ⟨_,b⟩ := corner_top (neg_ne_zero.mpr h)
  simp only [Same,SameTop,corner_bar,neg_neg,ratio_neg] at *
  exact ⟨⟨⟨_,_,a⟩,_,_,b⟩,⟨_,_,b⟩,_,_,a⟩

theorem taller {k : ℤ} {d f : R} (hk : k≠0) (hd : Edge d) (hf : SameTop k f) :
    bottom k*d+f ≠ 0 ∧ k+(2+max (-k) 0)+high d-1 ≤ high (bottom k*d+f) := by
  obtain ⟨_,_,_,a,h⟩ := hd
  obtain ⟨_,_,b⟩ := hf
  obtain ⟨_,u⟩ := corner_top (neg_ne_zero.mpr hk)
  rw [top_high a,bottom]
  exact survive (((top_T k).mul u).mul a) b (by rw [ratio_neg]; omega)

theorem wider {k : ℤ} {f : R} {p : Coord} (hk : k≠0) (h : Track p) (e : p≠seed)
    (hf : Same k f) :
    bottom k*p.2+f ≠ 0 ∧ width p.1 < width (bottom k*p.2+f) := by
  obtain ⟨_,w,a,b⟩ := h.both e
  have t := taller hk a hf.1
  have u := taller (neg_ne_zero.mpr hk) b hf.2
  refine ⟨t.1,?_⟩
  rw [w,width,width,map_add,map_mul,bottom_bar]
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank

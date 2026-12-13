import Proofs.CompassIncidenceWords

/-! Trim arbitrary vertex factors from both ends of a reduced word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


structure Outer (w : Walk) : Prop where
  reduced : FreeGroup.IsReduced w
  off : out w ≠ []
  first : ∀ i d v, w = (i,d)::v → i ≠ 0 ∧ i ≠ 1
  last : ∀ i d v, w = v ++ [(i,d)] → i ≠ 0 ∧ i ≠ 1

def Bad (w : Walk) := FreeGroup.IsReduced w ∧ out w ≠ [] ∧ accepts (vec (Y w))

theorem inside_letter {i : ℤ} (hi : i=0 ∨ i=1) (d : Bool) :
    out [(i,d)] = [] ∧ Y [(i,d)] ∈ H := by
  have he : out [(i,d)] = [] := by rw [out,ite_eq_left hi]; rfl
  exact ⟨he,_,he,rfl⟩

theorem Bad.left {v w : Walk} (h : Bad (v++w)) (e : out v = []) : Bad w := by
  obtain ⟨hr,hn,ha⟩ := h
  rw [out_append,e,List.nil_append] at hn
  rw [Y_append,accepts_prefix (show Y v ∈ H from ⟨v,e,rfl⟩)] at ha
  exact ⟨hr.infix ⟨v,[],by simp⟩,hn,ha⟩

theorem Bad.right {v w : Walk} (h : Bad (v++w)) (e : out w = []) : Bad v := by
  obtain ⟨hr,hn,ha⟩ := h
  rw [out_append,e,List.append_nil] at hn
  rw [Y_append,accepts_suffix (show Y w ∈ H from ⟨w,e,rfl⟩)] at ha
  exact ⟨hr.infix ⟨[],w,by simp⟩,hn,ha⟩

theorem trim {w : Walk} (h : Bad w) :
    ∃ v, Outer v ∧ accepts (vec (Y v)) ∧ v.length ≤ w.length := by
  classical
  have he : ∃ n, ∃ l, Bad l ∧ l.length=n := ⟨_,w,h,rfl⟩
  obtain ⟨v,hv,e⟩ := Nat.find_spec he
  have hl (l : Walk) (a : Bad l) : v.length ≤ l.length :=
    e.symm ▸ Nat.find_min' he ⟨_,a,rfl⟩
  refine ⟨v,⟨hv.1,hv.2.1,?_,?_⟩,hv.2.2,hl w h⟩
  · rintro i d l rfl
    by_contra! hh
    have := hl l (Bad.left (v := [(i,d)]) hv (inside_letter (i := i) (by omega) d).1)
    simp at this
  · rintro i d l rfl
    by_contra! hh
    have := hl l (hv.right (inside_letter (i := i) (by omega) d).1)
    simp at this

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence

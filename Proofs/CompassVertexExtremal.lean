import Proofs.CompassVertexHead

/-! A split trace can only occur at one of the two extremal words. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


private theorem bounds (w : List ℤ) :
    0 ≤ mass w ∧ w.sum ≤ mass w ∧ 0 ≤ defects w := by
  induction w with
  | nil => simp [mass,defects]
  | cons i l ih =>
    simp only [mass,defects,List.map_cons,List.sum_cons,cost,loss] at *
    split <;> omega

private theorem compare_pair {h k r a b : ℤ} (x : Top (T a+T b) h k r) (hh : a+b+1 < 2*h) :
    h = max a b ∧ r = 0 := by
  have e : h = a ∨ h = b := by
    by_contra! he
    have := x.first
    simp [T,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_single,he.1.symm,he.2.symm] at this
    exact x.nz this.symm
  have hz : r = 0 := by
    have hs := x.second
    have hi : a ≠ h-1 := by omega
    have hj : b ≠ h-1 := by omega
    simp [T,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_single,hi,hj] at hs
    exact hs.resolve_left x.nz
  exact ⟨by omega,hz⟩



private theorem extremal (w : List ℤ) (hd : defects w = 0) :
    (2*w.sum ≤ mass w ∧ -w.sum ≤ mass w) ∧
    (mass w ≤ 2*w.sum → ∀ i ∈ w, i=1) ∧
    (mass w ≤ -w.sum → ∀ i ∈ w, i= -1) := by
  induction w with
  | nil => simp [mass]
  | cons i l ih =>
    have hn := (bounds l).2.2
    change loss i + defects l = 0 at hd
    unfold loss at hd
    split at hd
    next hi =>
      obtain ⟨hl,hp,hm⟩ := ih (by omega)
      change (_ ≤ cost i + mass l ∧ _ ≤ cost i + mass l) ∧
        (cost i + mass l ≤ _ → _) ∧ (cost i + mass l ≤ _ → _)
      simp only [List.sum_cons,cost]
      refine ⟨by omega,?_,?_⟩
      · intro hh j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · omega
        · exact hp (by omega) j hj
      · intro hh j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · omega
        · exact hm (by omega) j hj
    next => omega

theorem flat {w : List ℤ} {k p : ℤ} (hz : 0 ∉ w) (hn : w ≠ []) (hs : w.sum = k)
    (ht : plane (blocks w) = T p + T (k-p)) (hg : (2*p-k)^2 ≤ 9*k^2) :
    ((∀ i ∈ w, i=1) ∨ ∀ i ∈ w, i= -1) ∧ (p= -k ∨ p=2*k) := by
  obtain ⟨a,ha⟩ := trace_top hz hn
  rw [ht] at ha
  have hh : p + (k-p) + 1 < 2*mass w := by
    obtain _|⟨i,l⟩ := w
    · contradiction
    rw [List.sum_cons] at hs
    change _ < 2*(cost i + mass l)
    unfold cost
    have := bounds l
    omega
  obtain ⟨he,hz⟩ := compare_pair ha hh
  obtain ⟨hl,hp,hm⟩ := extremal w hz
  have hu : (p-2*k)*(p+k) ≤ 0 := by nlinarith
  rcases mul_nonpos_iff.mp hu with h|h
  · exact ⟨.inr (hm (by omega)),by omega⟩
  · exact ⟨.inl (hp (by omega)),by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum

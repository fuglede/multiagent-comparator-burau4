import Proofs.TurnMeeting

/-! A Laurent polynomial with three consecutive positive monomials
and two negative ones. If two such expressions coincide, the span
controls even differences between the two descriptions. -/
namespace Burau4.TurnCollection.Sides
open LaurentPolynomial TurnDegrees
noncomputable section

def shape (w u v : ℤ) : R :=
  T (w-1) + T w + T (w+1) - T (w+u) - T (w+v)

structure Span (f : R) (lo hi : ℤ) : Prop where
  low : f.coeff lo ≠ 0
  high : f.coeff hi ≠ 0
  inside : ∀ i, f.coeff i ≠ 0 → lo ≤ i ∧ i ≤ hi

variable {w u v w' u' v' lo hi : ℤ}

private theorem coeff (w u v i : ℤ) :
    (shape w u v).coeff i =
      (if w-1 = i then 1 else 0) + (if w = i then 1 else 0) +
      (if w+1 = i then 1 else 0) - (if w+u = i then 1 else 0) -
      (if w+v = i then 1 else 0) := by
  simp [shape,T,-single_eq_C_mul_T,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

private theorem positive (w u v : ℤ) :
    ∃ i, 0 < (shape w u v).coeff i := by
  by_cases a : u ≠ -1 ∧ v ≠ -1
  · exact ⟨w-1,by rw [coeff]; split_ifs <;> omega⟩
  by_cases b : u ≠ 0 ∧ v ≠ 0
  · exact ⟨w,by rw [coeff]; split_ifs <;> omega⟩
  exact ⟨w+1,by rw [coeff]; split_ifs <;> omega⟩

theorem span (w u v : ℤ) : ∃ lo hi, Span (shape w u v) lo hi := by
  obtain ⟨i,hi⟩ := positive w u v
  let s := (shape w u v).coeff.support
  have hn : s.Nonempty := ⟨i,Finsupp.mem_support_iff.mpr hi.ne'⟩
  refine ⟨s.min' hn,s.max' hn,Finsupp.mem_support_iff.mp (s.min'_mem hn),
    Finsupp.mem_support_iff.mp (s.max'_mem hn),?_⟩
  intro j hj
  exact ⟨s.min'_le j (Finsupp.mem_support_iff.mpr hj),s.le_max' j (Finsupp.mem_support_iff.mpr hj)⟩

private theorem left_pos (w u : ℤ) (hv : 1 < v) :
    ∃ i, i ≤ w ∧ 0 < (shape w u v).coeff i := by
  by_cases h : u = 0
  · exact ⟨w-1,by omega,by rw [coeff]; split_ifs <;> omega⟩
  exact ⟨w,le_rfl,by rw [coeff]; split_ifs <;> omega⟩

private theorem right_pos (w u : ℤ) (hv : v < -1) :
    ∃ i, w ≤ i ∧ 0 < (shape w u v).coeff i := by
  by_cases h : u = 0
  · exact ⟨w+1,by omega,by rw [coeff]; split_ifs <;> omega⟩
  exact ⟨w,le_rfl,by rw [coeff]; split_ifs <;> omega⟩

private theorem upper (h : Span (shape w u v) lo hi) (hv : 1 < v) :
    w + v ≤ hi ∧ v ≤ hi-lo := by
  obtain ⟨i,hl,hp⟩ := left_pos w u hv
  have := h.inside i hp.ne'
  have := h.inside (w+v) (by rw [coeff]; split_ifs <;> omega)
  omega

private theorem lower (h : Span (shape w u v) lo hi) (hv : v < -1) :
    lo ≤ w + v ∧ -v ≤ hi-lo := by
  obtain ⟨i,hl,hp⟩ := right_pos w u hv
  have := h.inside i hp.ne'
  have := h.inside (w+v) (by rw [coeff]; split_ifs <;> omega)
  omega

theorem spread (h : Span (shape w u v) lo hi) :
    max 2 (3-v) + max 2 (3+v) ≤ 6+(hi-lo) := by
  have := h.inside lo h.low
  by_cases h₁ : 1 < v
  · have := upper h h₁
    omega
  by_cases h₂ : v < -1
  · have := lower h h₂
    omega
  omega

/-- Only the single-monomial case can cost two extra degrees. -/
theorem crossing (h : Span (shape w u v) lo hi)
    (he : shape w u v = shape w' u' v') :
    max 0 v + max 0 (-v') ≤ hi-lo+1 ∨ (lo = hi ∧ v = 1 ∧ v' = -1) := by
  have := h.inside lo h.low
  have h' : Span (shape w' u' v') lo hi := he ▸ h
  by_cases hv : 1 < v
  · obtain ⟨hh,hv₁⟩ := upper h hv
    by_cases hv' : v' < -1
    · obtain ⟨hl,_⟩ := lower h' hv'
      obtain ⟨i,hi,hp⟩ := left_pos w u hv
      have hw : w'-1 ≤ i := by
        rw [he,coeff] at hp
        by_contra! h
        split_ifs at hp <;> omega
      omega
    omega
  by_cases hv' : v' < -1
  · have := lower h' hv'
    omega
  omega

end
end Burau4.TurnCollection.Sides

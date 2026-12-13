import Proofs.CompassIncidenceForms

/-! Recover the support endpoints of a column from the three eigenforms. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


namespace Col

theorem peak_cancel {f g : R} {h i j : ℤ} (e : Peak f h) (a : Peak (f*g) i)
    (hj : h+j = i) : Peak g j := by
  have hn : g ≠ 0 := by intro hz; exact a.ne (by rw [hz,mul_zero])
  obtain ⟨k,_,b,_⟩ := finite_ends hn
  have u : Peak g k := b.hi
  have := (e.mul u).unique a
  rwa [show j = k by omega]

theorem cap_cancel {f g : R} {h i j : ℤ} (e : Peak f h) (a : Cap (f*g) i)
    (hj : i ≤ h+j) : Cap g j := by
  by_cases hn : g = 0
  · rw [hn]; exact cap_zero _
  obtain ⟨k,_,b,_⟩ := finite_ends hn
  have u : Peak g k := b.hi
  have := (e.mul u).le a
  exact u.cap.mono (by omega)

def diff (v : Col) := v.y+v.c
def aux (v : Col) := v.y+T (-1)*v.c

theorem forms_diff (v : Col) :
    (T 1 + -1)*diff v = plus v + -flat v ∧
    (T (-1) + -1)*aux v = minus v + -flat v ∧
    (1+ -T (-1))*v.c = diff v + -aux v := by
  simp only [plus,minus,flat,diff,aux]
  refine ⟨by ring,?_,by ring⟩
  linear_combination -v.c*unit_T

theorem factors :
    Peak (T 1 + -1) 1 ∧ Peak (T (-1) + -1) 0 ∧ Peak (1+ -T (-1)) 0 :=
  ⟨(peak_T 1).add peak_one.neg.cap (by decide),peak_one.neg.after (peak_T (-1)).cap (by decide),
    peak_one.add (peak_T (-1)).neg.cap (by decide)⟩

theorem recover_regular {v : Col} {h : ℤ} (u : Peak (plus v) (h+1))
    (w : Cap (flat v) (h-2)) (b : Cap (minus v) (h-2)) : Regular v h := by
  obtain ⟨r,s,t⟩ := factors
  obtain ⟨e,f,g⟩ := forms_diff v
  have d : Peak (diff v) h :=
    peak_cancel r (e.symm ▸ u.add w.neg (by omega) : Peak ((T 1 + -1)*diff v) (h+1)) (by omega)
  have a : Cap (aux v) (h-2) := by
    apply cap_cancel s (i := h-2) _ (by omega)
    rw [f]; exact b.add w.neg le_rfl le_rfl
  have c : Peak v.c h := by
    apply peak_cancel t (i := h) _ (by omega)
    rw [g]; exact d.add a.neg (by omega)
  have x : Peak v.x h := by
    rw [show v.x = -diff v + (flat v + -(T (-1)*v.c)) by unfold flat diff; ring]
    exact d.neg.add (w.add (c.shift (-1)).neg.cap (j := h-1) (by omega) (by omega)) (by omega)
  have y : Peak v.y (h-1) := by
    rw [show v.y = -(T (-1)*v.c) + aux v by unfold aux; ring,sub_eq_neg_add]
    exact (c.shift (-1)).neg.add a (by omega)
  exact ⟨⟨x,y.cap,c⟩,y⟩

theorem recover_tie {v : Col} {h : ℤ} (u : Cap (plus v) h)
    (w : Peak (flat v) h) (b : Cap (minus v) (h-1)) :
    Peak v.c h ∧ Peak v.y h := by
  obtain ⟨r,s,t⟩ := factors
  obtain ⟨e,f,g⟩ := forms_diff v
  have d : Cap (diff v) (h-1) := by
    apply cap_cancel r (i := h) _ (by omega)
    rw [e]; exact u.add w.neg.cap le_rfl le_rfl
  have a : Peak (aux v) h := by
    apply peak_cancel s (i := h) _ (by omega)
    rw [f]; exact w.neg.after b (by omega)
  have c : Peak v.c h := by
    apply peak_cancel t (i := h) _ (by omega)
    rw [g]; exact a.neg.after d (by omega)
  refine ⟨c,?_⟩
  rw [show v.y = diff v + -v.c by unfold diff; ring]
  exact c.neg.after d (by omega)

end Col

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence

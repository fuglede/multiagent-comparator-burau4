import Proofs.CompassCrestResidueRun

/-! A nonzero matrix entry for every alternating product on two levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

def framed (i q : ℤ) (x : F2) := crossGen^i*x*crossGen^(-q)

theorem frame_one (i j k : ℤ) :
    framed i j (generator i k) = axisGen^k * crossGen^(i-j) := by
  simp only [framed,generator,sub_eq_add_neg,zpow_add,zpow_neg]
  group

theorem frame_more (i j q k : ℤ) (x : F2) :
    framed i q (generator i k*x) = axisGen^k * (crossGen^(i-j)*framed j q x) := by
  simp only [framed,generator,sub_eq_add_neg,zpow_add,zpow_neg]
  group

theorem frame_move (i j q : ℤ) (x : F2) :
    framed j q x = crossGen^(j-i)*framed i q x := by
  simp only [framed,sub_eq_add_neg,zpow_add,zpow_neg]
  group

theorem frame_kernel {x : F2} (hx : rho (foldFree x) = 1) (i : ℤ) :
    X (framed i i x) 2 0 = 0 := by
  have t : X x = X 1 := rho_eq.mpr (by simpa using hx)
  have e : X (framed i i x) = X (framed i i 1) := by
    simp only [framed,X_mul,t]
  rw [e,show framed i i 1=1 by simp [framed],X_one]
  simp

def AtHead (m i j k : ℤ) (x : F2) :=
  ∃ q y, (q=i ∨ q=j) ∧ framed i q x = axisGen^k*y ∧ Lane m (view (i-j) y)

variable {m i j k l : ℤ} {x : F2}

theorem AtHead.start (m k : ℤ) (d : 2 ≤ |i-j|) :
    AtHead m i j k (generator i k) :=
  ⟨j,_,.inr rfl,frame_one _ _ _,Lane.initial m d⟩

theorem AtHead.same (h : AtHead m i j k x) (l : ℤ) :
    AtHead m i j (l+k) (generator i l*x) := by
  obtain ⟨q,y,t,e,f⟩ := h
  refine ⟨q,y,t,?_,f⟩
  rw [frame_more i i,sub_self,zpow_zero,one_mul,e,zpow_add,mul_assoc]

theorem AtHead.switch (h : AtHead m i j k x) (hm : 3 ≤ m) (t : m ∣ k) (hk : k≠0)
    (d : 2 ≤ |j-i|) (l : ℤ) :
    AtHead m j i l (generator j l*x) := by
  obtain ⟨q,y,hq,e,f⟩ := h
  have hf : flip (i-j) (j-i) = true := by
    rw [show j-i= -(i-j) by omega]
    exact flip_neg (i := i-j) (by rw [abs_eq_max_neg] at d; omega)
  refine ⟨q,_,hq.symm,?_,f.advance hm t hk d hf⟩
  rw [frame_more j i,e]


theorem AtHead.detect (h : AtHead m i j k x) (hm : 3 ≤ m) (t : m ∣ k) (hk : k≠0)
    (d : 2 ≤ |j-i|) : ∃ q, (q=i ∨ q=j) ∧ X (framed q q x) 2 0 ≠ 0 := by
  obtain ⟨q,y,hq,e,f⟩ := h
  refine ⟨q,hq,?_⟩
  rcases hq with rfl|rfl
  · rw [e,X_mul,axis_matrix]
    simpa [diagonalStep] using f.ne
  · have hf : flip (i-q) (q-i) = true := by
      rw [show q-i= -(i-q) by omega]
      exact flip_neg (i := i-q) (by rw [abs_eq_max_neg] at d; omega)
    rw [frame_move i q q,e]
    exact (f.advance hm t hk d hf).ne

theorem AtHead.nontrivial (h : AtHead m i j k x) (hm : 3 ≤ m) (t : m ∣ k) (hk : k≠0)
    (d : 2 ≤ |j-i|) : rho (foldFree x) ≠ 1 := by
  obtain ⟨q,_,e⟩ := h.detect hm t hk d
  exact fun a => e (frame_kernel a q)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest

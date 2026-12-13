import Proofs.CompassSignalCurve

/-! A collision-free family of unbounded length, allowing ties rounded upward. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

def Fits (D : ℤ) : Curve → List ℤ → Prop
  | _, [] => True
  | t, i::l => (-D < 2*(D*i-t.head) ∧ 2*(D*i-t.head) ≤ D) ∧ Fits D t.next l

def Curve.bias (t : Curve) : Curve := ⟨4*t.u+1,4*t.v,4*t.w,4*t.alt,4*t.x,4*t.y⟩

theorem bias_next (t : Curve) : t.bias.next = t.next.bias := by
  simp [Curve.bias,Curve.next]; omega

theorem bias_head (t : Curve) : t.bias.head = 4*t.head+1 := by
  simp [Curve.bias,Curve.head]; omega

theorem nearest {D i x : ℤ} (hD : 0 < D)
    (h : -D < 2*(D*i-x) ∧ 2*(D*i-x) ≤ D) (j : ℤ) :
    4*D*i^2-2*(4*x+1)*i ≤ 4*D*j^2-2*(4*x+1)*j ∧
    (4*D*i^2-2*(4*x+1)*i = 4*D*j^2-2*(4*x+1)*j → i = j) := by
  rcases lt_trichotomy i j with hl|rfl|hg
  · have hb : 0 < 4*D*(j+i)-2*(4*x+1) := by
      nlinarith [show -D+1 ≤ 2*(D*i-x) by omega,mul_nonneg hD.le (show 0 ≤ j-i-1 by omega)]
    have he := mul_pos (sub_pos.mpr hl) hb
    constructor
    · nlinarith
    · intro e; exfalso; nlinarith
  · simp
  · have hb : 0 < 2*(4*x+1)-4*D*(i+j) := by
      nlinarith [mul_nonneg hD.le (show 0 ≤ i-j-1 by omega)]
    have he := mul_pos (sub_pos.mpr hg) hb
    constructor
    · nlinarith
    · intro e; exfalso; nlinarith

theorem Fits.minimizes {D : ℤ} (hD : 0 < D) {t : Curve} {p q : List ℤ}
    (h : Fits D t p) (hl : p.length = q.length) :
    cost (4*D) t.bias p ≤ cost (4*D) t.bias q ∧
    (cost (4*D) t.bias p = cost (4*D) t.bias q → p = q) := by
  induction p generalizing q t with
  | nil => cases q <;> simp_all
  | cons i p ih =>
    cases q with
    | nil => simp at hl
    | cons j q =>
      rw [Fits] at h
      obtain ⟨a,b⟩ := nearest hD h.1 j
      obtain ⟨c,d⟩ := ih h.2 (by simpa using hl : p.length = q.length)
      rw [cost_cons,cost_cons,bias_head,bias_next]
      exact ⟨add_le_add a c,fun e => by rw [b (by omega),d (by omega)]⟩

theorem pathM_rigid {p q : List ℤ} {D : ℤ} {t : Curve} (hD : 0 < D)
    (hf : Fits D t (stairs p)) (h : pathM p = pathM q) : p = q := by
  have hl : (stairs p).length = (stairs q).length := by
    rw [length_stairs,length_stairs,pathM_length h]
  exact stairs_injective ((hf.minimizes hD hl).2 (cost_equal h _ _))

end
end Burau4.Compass.Signal

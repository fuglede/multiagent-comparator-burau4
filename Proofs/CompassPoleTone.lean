import Proofs.CompassPoleTriangle

/-! An additive coordinate up to sign, selected by a common exponent parity. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def quiet (k : ℤ) (s : Data) := parity k = 1 → s.c = 0 ∧ s.p = 0
def tone (k : ℤ) (s : Data) := if parity k=1 then s.q else s.c
def scale (k : ℤ) := if parity k=1 then 2*|k| else 2

theorem scale_pos {k : ℤ} (h : k ≠ 0) : 0 < scale k := by
  have := abs_pos.mpr h; rw [scale]; split <;> omega

theorem quiet.mul {k : ℤ} {s t : Data} (h : quiet k s) (g : quiet k t) :
    quiet k (join s t) := by
  intro e
  simp [join,(h e).1,(h e).2,(g e).1,(g e).2]

theorem tone_join {k : ℤ} {s t : Data} (h : quiet k s) :
    tone k (join s t) = tone k s * t.e + tone k t := by
  unfold tone; split
  next e => simp [join,(h e).1]
  next => rfl

theorem tone_zero {k : ℤ} {s : Data} (h : quiet k s) (g : viable s) : tone k s = 0 := by
  rw [tone]; split
  next e =>
    have u := (h e).2
    have v := g.2
    unfold EqualSize at v; omega
  next => exact g.1

def Signed (k l : ℤ) := l=k ∨ l= -k

theorem parity_eq {k l : ℤ} (h : Signed k l) : parity l = parity k := by
  rcases h with rfl|rfl
  · rfl
  · exact parity_neg _

theorem quiet_gen {k l : ℤ} (i : ℤ) (h : Signed k l) : quiet k (datum i l) := by
  intro e
  simp [datum,block,parity_eq h,e]

theorem rate_size (i k : ℤ) : |rate i k| = |k| := by
  rcases (crossing i).tag with e|e <;> simp [rate,e]

theorem tone_gen {k l : ℤ} (i : ℤ) (h : Signed k l) :
    |tone k (datum i l)| = scale k * spanN i := by
  have he : |l| = |k| := by rcases h with rfl|rfl <;> simp
  unfold tone scale
  split
  next e =>
    simp [datum,block,parity_eq h,e,abs_mul,spanN,rate_size,he]
    ring
  next e =>
    have u := (signs k).resolve_left e
    simp [datum,block,parity_eq h,u,abs_mul,spanN]
    ring

theorem tone_suffix {k : ℤ} {s : Data} {e M b : ℤ} (h : quiet k s) (he : e=1 ∨ e= -1) :
    |tone k (join s (insideData e M b))| = |tone k s| := by
  rw [tone_join h,show tone k (insideData e M b) = 0 by simp [tone,insideData],add_zero]
  rcases he with rfl|rfl <;> simp [insideData]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole

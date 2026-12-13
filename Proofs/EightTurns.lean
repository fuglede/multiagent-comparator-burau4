import Proofs.TurnLeading

/-! Compare five turns with the other three. A drop of at least two
degrees requires both shorter routes to compete. Alternating the
direction of traversal then rules out a cyclic maximum. -/
namespace Burau4.TurnDegrees
open NormalizedReflectionFrame
noncomputable section

structure Oct where
  a : Sharp
  b : Sharp
  c : Sharp
  d : Sharp
  e : Sharp
  f : Sharp
  g : Sharp
  h : Sharp

namespace Oct
def rot (o : Oct) : Oct := ⟨o.b,o.c,o.d,o.e,o.f,o.g,o.h,o.a⟩
def prev (o : Oct) : Oct := ⟨o.h,o.a,o.b,o.c,o.d,o.e,o.f,o.g⟩
def rev (o : Oct) : Oct :=
  ⟨o.d.flip,o.c.flip,o.b.flip,o.a.flip,o.h.flip,o.g.flip,o.f.flip,o.e.flip⟩

def Closed (o : Oct) : Prop :=
  o.a.step * o.b.step * o.c.step * o.d.step * o.e.step * o.f.step * o.g.step * o.h.step = 1

theorem Closed.rot {o : Oct} (h : o.Closed) : o.rot.Closed := by
  simp only [Closed,Oct.rot,mul_assoc] at *
  simpa only [mul_assoc] using mul_eq_one_comm.mp h

theorem Closed.prev {o : Oct} (h : o.Closed) : o.prev.Closed :=
  h.rot.rot.rot.rot.rot.rot.rot

theorem Closed.rev {o : Oct} (h : o.Closed) : o.rev.Closed := by
  have he := congrArg (fun x : Mˣ => swap * x⁻¹ * swap) h.rot.rot.rot.rot
  have hs (x : Mˣ) : swap * (swap * x) = x := by rw [← mul_assoc,swap_square,one_mul]
  simp only [Oct.rot,Sharp.step,turn,mul_inv_rev,swap_inv,inv_one,mul_one,
    mul_assoc,hs,swap_square] at he
  simpa only [Closed,Oct.rev,Sharp.flip,Sharp.step,turn,mul_assoc] using he

private theorem three_back (e f g : Sharp) :
    ((e.step * f.step * g.step)⁻¹).val 0 0 = g.X⁻¹.val 1 2 * f.X⁻¹.val 2 1 := by
  simp only [Sharp.step,turn,mul_inv_rev,swap_inv,Units.val_mul]
  conv_lhs => rw [e.back.shape,f.back.shape,g.back.shape]
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  simp [hs]

private theorem routes (o : Oct) (h : o.Closed) :
    o.a.X.val 1 2 * o.b.X.val 2 2 * o.c.X.val 2 2 * o.d.X.val 2 1 +
    o.a.X.val 1 1 * o.c.X.val 1 2 * o.d.X.val 2 1 +
    o.a.X.val 1 2 * o.b.X.val 2 1 * o.d.X.val 1 1 =
    o.g.X⁻¹.val 1 2 * o.f.X⁻¹.val 2 1 := by
  have hh := h.prev
  simp only [Closed,Oct.prev] at hh
  rw [mul_assoc _ (o.f.step),mul_assoc _ (o.e.step),mul_eq_one_iff_eq_inv] at hh
  have he := congrArg (fun x : Mˣ => x.val 0 0) hh
  simp only [← mul_assoc o.e.step,three_back] at he
  simp [Sharp.step,turn_val,Matrix.mul_apply,Fin.sum_univ_three] at he ⊢
  rw [← he]
  ring

/-- Degree of the long route minus that of the route on the other side. -/
def U (o : Oct) : ℤ := o.a.B + o.b.L + o.c.L + o.d.C - o.g.B - o.f.C
def V (o : Oct) : ℤ := o.rev.U

/-- Saving in degree when the central index is skipped. -/
def gap (a b c : Sharp) : ℤ := a.B + b.L + c.C - a.H - c.H

private theorem compete (o : Oct) (h : o.Closed) (hu : 1 < o.U) :
    gap o.a o.b o.c ≤ 1 ∧ gap o.b o.c o.d ≤ 1 ∧
    (gap o.a o.b o.c ≤ 0 ∨ gap o.b o.c o.d ≤ 0) := by
  obtain ⟨_,_,_,ad,ab,_,_⟩ := o.a.front.coeffs
  obtain ⟨_,_,hb,_,_,bc,be⟩ := o.b.front.coeffs
  obtain ⟨_,_,hc,_,cb,_,ce⟩ := o.c.front.coeffs
  obtain ⟨_,_,_,dd,_,dc,_⟩ := o.d.front.coeffs
  obtain ⟨_,_,_,_,gb,_,_⟩ := o.g.rear.coeffs
  obtain ⟨_,_,_,_,_,fc,_⟩ := o.f.rear.coeffs
  have he := congrArg twist (routes o h)
  simp only [map_add,map_mul] at he
  have := o.g.front.balance
  have := o.f.front.balance
  unfold U Sharp.B Sharp.C at hu
  have ht := four_terms (((ab.mul be).mul ce).mul dc) ((ad.mul cb).mul dc)
    ((ab.mul bc).mul dd) (gb.mul fc) he (by omega) (by omega) (by omega)
  have := o.b.front.balance
  have := o.c.front.balance
  unfold gap Sharp.B Sharp.C
  omega

private theorem complement (a b c : Sharp) :
    gap a b c + gap c.flip b.flip a.flip = b.H + b.L := by
  have := a.sum
  have := c.sum
  simp only [gap, Sharp.flip_B, Sharp.flip_C]
  change _ + (c.B + b.H + a.C - c.L - a.L) = _
  omega

private theorem flip_H (a : Sharp) : a.flip.H = a.L := rfl
private theorem flip_L (a : Sharp) : a.flip.L = a.H := rfl

private theorem neighbors (o : Oct) :
    o.prev.V + o.rot.V = o.U + gap o.c.flip o.b.flip o.a.flip +
      gap o.d.flip o.c.flip o.b.flip := by
  have := o.a.sum
  have := o.b.sum
  have := o.c.sum
  have := o.d.sum
  simp only [V, U, gap, rev, prev, rot, Sharp.flip_B, Sharp.flip_C, flip_H, flip_L]
  omega

private def Local (x y z : ℤ) := y ≤ 1 ∨ y < x ∨ y < z

private theorem no_peak (o : Oct) (h : o.Closed) : Local o.prev.V o.U o.rot.V := by
  by_contra hn
  unfold Local at hn
  obtain ⟨hb,hc,ht⟩ := compete o h (by omega)
  have := complement o.a o.b o.c
  have := complement o.b o.c o.d
  have := o.b.plane.high
  have := o.b.plane.low
  have := o.c.plane.high
  have := o.c.plane.low
  have := neighbors o
  have hl : gap o.c.flip o.b.flip o.a.flip ≤ 1 :=
    (compete o.prev.rev h.prev.rev (show 1 < o.prev.V by omega)).1
  have hr : gap o.d.flip o.c.flip o.b.flip ≤ 1 :=
    (compete o.rot.rev h.rot.rev (show 1 < o.rot.V by omega)).2.1
  omega

private theorem no_peak_rev (o : Oct) (h : o.Closed) : Local o.prev.U o.V o.rot.U := by
  have ht := no_peak o.rev h.rev
  unfold Local at *
  simp only [V, U, rev, prev, rot, Sharp.flip_B, Sharp.flip_C, flip_L, flip_H] at ht ⊢
  omega

private theorem merge {a b c d : ℤ} (x y : ℤ) (hb : Local a b c) (hc : Local b c d) :
    Local (max x a) (max b c) (max d y) := by
  unfold Local at *
  omega

private theorem cyclic {a b c d e f g h : ℤ}
    (ha : Local h a b) (hb : Local a b c) (hc : Local b c d) (hd : Local c d e)
    (he : Local d e f) (hf : Local e f g) (hg : Local f g h) (hh : Local g h a) : a ≤ 1 := by
  have ab := merge g d ha hb
  have cd := merge a f hc hd
  have ef := merge c h he hf
  have gh := merge e b hg hh
  have left := merge (max e f) (max g h) ab cd
  have right := merge (max a b) (max c d) ef gh
  unfold Local at left right
  omega

private theorem bound (o : Oct) (h : o.Closed) : o.U ≤ 1 := by
  have rp (x : Oct) : x.rot.prev = x := rfl
  have pr (x : Oct) : x.prev.rot = x := rfl
  have h4 : o.prev.prev.prev.prev = o.rot.rot.rot.rot := rfl
  have h5 : o.rot.rot.rot.rot.rot = o.prev.prev.prev := rfl
  have b := no_peak_rev _ h.rot
  have c := no_peak _ h.rot.rot
  have d := no_peak_rev _ h.rot.rot.rot
  have e := no_peak _ h.rot.rot.rot.rot
  have f := no_peak_rev _ h.prev.prev.prev
  have g := no_peak _ h.prev.prev
  have k := no_peak_rev _ h.prev
  simp only [rp,pr,h4,h5] at b c d e f g k
  exact cyclic (no_peak o h) b c d e f g k

/-- The four forward comparisons on alternating starting points sum
to the sum of all eight positive low degrees. -/
theorem not_closed (o : Oct) : ¬ o.Closed := by
  intro h
  have h₀ := bound o h
  have h₂ := bound _ h.rot.rot
  have h₄ := bound _ h.rot.rot.rot.rot
  have h₆ := bound _ h.prev.prev
  simp only [U, rot, prev] at h₀ h₂ h₄ h₆
  have := o.a.plane.low
  have := o.b.plane.low
  have := o.c.plane.low
  have := o.d.plane.low
  have := o.e.plane.low
  have := o.f.plane.low
  have := o.g.plane.low
  have := o.h.plane.low
  omega

end Oct

theorem eight_ne (a b c d e f g h : Sharp) :
    a.step * b.step * c.step * d.step * e.step * f.step * g.step * h.step ≠ 1 :=
  Oct.not_closed ⟨a,b,c,d,e,f,g,h⟩

end
end Burau4.TurnDegrees

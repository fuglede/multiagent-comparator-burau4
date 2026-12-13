import Proofs.CompassIncidenceForm

/-! Width bounds the integral slope and the number of reflections in a correcting prefix. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def excessWidth (p : Coord) := width p.2 + 1 - high (balance p)

theorem excess_vec (x : F2) :
    excessWidth (vec x) = width (X x 2 0) + 1 - width (X x 0 0) := by
  rw [excessWidth,balance_vec,high_sq]; rfl

theorem excess_turn (i : ℤ) (p : Coord) : excessWidth (turn i p) = excessWidth p := by
  rw [excessWidth,balance_turn]; rfl

theorem Built.gain {p : Coord} (b : Built p) {i : ℤ} (hi : i ≠ 0)
    (hs : i ≠ -1 ∨ ¬ onLine p) :
    excessWidth p + max 3 (|i+1|+1) ≤ excessWidth (mirror (turn i p)) := by
  obtain ⟨h,l,d,a,hd⟩ := built_ends b
  have he : i ≠ d-1 := by rcases hd with hd|⟨hd,hp⟩ <;> simp_all
  have u := (measure a.snd).2.1
  have v := (measure (a.step hi he).snd).2.1
  rw [excessWidth,excessWidth,balance_mirror,balance_turn,u,v]
  rw [abs_eq_max_neg]; omega

theorem Built.slope {p : Coord} (b : Built p) :
    ∃ k, Local p k ∧ ((excessWidth p = 0 ∧ k = 0 ∧ onLine p) ∨
      (3 ≤ excessWidth p ∧ |k| < excessWidth p)) := by
  induction b with
  | start hn h => exact ⟨0,local_line h,.inl ⟨by rw [excessWidth,line_width h hn,sub_self],rfl,h⟩⟩
  | step b i hi hs ih =>
    obtain ⟨k,h,e⟩ := ih
    have := b.gain hi hs
    simp only [abs_eq_max_neg] at this e
    exact ⟨_,(h.move i).flip,.inr (by rw [abs_eq_max_neg]; omega)⟩

theorem Reach.bound {p : Coord} (h : Reach p) (hn : p ≠ 0) :
    ∃ k, Local p k ∧ ((excessWidth p = 0 ∧ k = offset p ∧ onLine (align p)) ∨
      (3 ≤ excessWidth p ∧ |k-offset p| < excessWidth p)) := by
  obtain ⟨i,q,b,rfl⟩ := h.normal hn
  obtain ⟨k,e,s⟩ := b.slope
  obtain ⟨j,l,d,a,_⟩ := built_ends b
  refine ⟨k+i,e.move i,?_⟩
  rw [excess_turn,align,(measure_turn a i).1,turn_left]
  rcases s with ⟨u,rfl,t⟩|u
  · exact .inl ⟨u,zero_add _,t⟩
  · right; simpa using u



theorem Reach.shorten {p : Coord} (h : Reach p) (e : ¬ onLine (align p)) :
    0 ≤ excessWidth (peel p) ∧ excessWidth (peel p) + 3 ≤ excessWidth p := by
  have hn : p ≠ 0 := by rintro rfl; exact e on_zero
  have hq : peel p ≠ 0 := mirror_ne (turn_ne _ hn)
  obtain ⟨_,_,u⟩ := ((reach_peel p).mpr h).bound hq
  have hm := h.decreases e
  have hw (v : Coord) (hv : v ≠ 0) (ht : Reach v) : 0 ≤ width v.2 := by
    obtain ⟨_,_,a,b⟩ := finite_ends (ht.shape hv).2.1
    rwa [(measure a).2.1]
  refine ⟨by omega,?_⟩
  have hb : balance (peel p) = balance p := by rw [peel,balance_mirror,align,balance_turn]
  rw [excessWidth,excessWidth,hb]
  have := hw p hn h
  unfold mass at hm
  omega

theorem check_exact {n : ℕ} {p : Coord} (h : check n p) : Reach p := by
  induction n generalizing p with
  | zero => exact reach_align p h
  | succ n ih =>
    rw [check] at h
    exact h.elim (reach_align _) (fun e => (reach_peel _).mp (ih e.2))

theorem Reach.fuel {p : Coord} (h : Reach p) (n : ℕ) (hn : (excessWidth p).toNat / 3 ≤ n) :
    check n p := by
  induction n generalizing p with
  | zero =>
    rw [check]
    by_contra he
    have := h.shorten he
    omega
  | succ n ih =>
    rw [check]
    by_cases he : onLine (align p)
    · exact .inl he
    have := h.shorten he
    exact .inr ⟨h.decreases he,ih ((reach_peel _).mpr h) (by omega)⟩

theorem bounded_scan (p : Coord) :
    accepts p ↔ check ((excessWidth p).toNat / 3) p :=
  (accepts_iff p).trans ⟨fun h => h.fuel _ le_rfl,check_exact⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence

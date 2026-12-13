import Proofs.CompassFlankMismatch

/-! In either order the last column of the middle factor must be the last basis vector. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem reach_zero {p : Coord} (h : Reach p) (e : p.1=0) : p.2=0 := by
  by_contra ht
  exact (h.shape (fun z => ht (congrArg Prod.snd z))).1 e

theorem reach_width {p : Coord} (h : Reach p) (e : p.2≠0) : width p.2 ≤ width p.1 := by
  obtain ⟨_,_,a|a⟩ := h.shape (fun z => e (congrArg Prod.snd z))
  · omega
  have t := eq_neg_of_add_eq_zero_left a
  change T (-offset p)*p.1 = -p.2 at t
  obtain ⟨_,_,b,_⟩ := finite_ends e
  have c := (measure b.neg).2.1
  rw [← t,width_mul (Col.peak_T _).ne (h.shape (fun z => e (congrArg Prod.snd z))).1,
    (measure (ends_T _)).2.1] at c
  rw [(measure b).2.1]
  omega

theorem collapse {p : Coord} {g f : R} {k : ℤ} (h : Track p) (hk : k≠0)
    (hg : g≠0) (hf : Same k f)
    (a : Reach (g*p.1,g*(bottom k*p.2+f))) : p=seed := by
  by_contra e
  obtain ⟨u,v⟩ := wider hk h e hf
  have t := reach_width a (mul_ne_zero hg u)
  dsimp only at t
  rw [width_mul hg u,width_mul hg (h.both e).1] at t
  omega

def through (p : Coord) (m k l : ℤ) : Coord :=
  (jump l*p.1,jump k*(T m*corner l) + bottom k*(jump l*p.2))

theorem through_seed {p : Coord} {m k l : ℤ} (h : Track p) (hk : k≠0)
    (hl : Pole.Signed k l) (a : Reach (through p m k l)) : p=seed := by
  obtain ⟨u,v⟩ := same_corner hk
  unfold through at a
  rcases hl with rfl|rfl
  · apply collapse h hk (jump_ne hk) (u.shift m)
    convert a using 1
    congr 1; ring
  · apply collapse h hk (jump_ne (neg_ne_zero.mpr hk)) ((v.shift m).shift k).neg
    convert a using 1
    congr 1
    linear_combination -(T m * corner (-k))*jump_neg k

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank

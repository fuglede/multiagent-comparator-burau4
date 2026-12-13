import Proofs.CompassBeaconShort

/-! A nondegenerate pairing has width zero or at least three. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open Middle Descent
variable {x y : F2} {a b d : ℤ}

theorem link_at_one (x y : F2) : mom 0 (link x y)= -1 := by
  rw [link_eq]
  obtain ⟨j,h⟩ := power_value (x⁻¹*y)
  have e (i k : Fin 3) : mom 0 (X (x⁻¹*y) i k) = powerB j i k :=
    congrArg (fun A : Mat => A i k) h
  rw [probe_eq]
  simp only [map_add,(moments_mul _ _).1,e,Sides.S,map_neg,mom_t,crossing_matrix]
  norm_num
  ring

structure Narrow (x y : F2) (a b : ℤ) : Prop where
  out : link x y= -T a
  back : link y x= -T b
  sum : a+b=0

theorem Narrow.flip (e : Narrow x y a b) : Narrow y x b a :=
  ⟨e.back,e.out,(add_comm b a).trans e.sum⟩

theorem Edge.divide (e : Edge x y a b d) : Narrow x y a b ∨ (2 < a+b ∧ d=a+b) := by
  by_cases t : 2 < a+b
  · have u := (show Col.Peak base 1 from base_ends.hi).mul (show Col.Peak base 1 from base_ends.hi)
    have w := (e.out.mul e.back).neg.after u.cap t
    rw [← sub_eq_add_neg] at w
    exact .inr ⟨t,e.cross.unique w⟩
  have w : TurnDegrees.Ends (link x y) a b := ⟨e.out,by rw [← link_bar]; exact e.back⟩
  have s := (ends_T b).mul w
  rw [neg_add_cancel] at s
  have p : Sides.S ∣ T b*link x y-T b := by
    simpa only [mul_sub,mul_one] using dvd_mul_of_dvd_right (link_special x y) (T b:R)
  have l : mom 0 (T b*link x y)= -1 := by rw [(moments_mul _ _).1,mom_t,link_at_one]; simp
  rcases short_cases s (by omega) l p with r|r
  · left
    have z := (show Col.Peak (T b*link x y) (b+a) from s.hi)
    rw [r] at z
    have c := z.unique (show Col.Peak 1 0 from ends_one.hi).neg
    have u : link x y= -T a := by
      apply mul_left_cancel₀ (peak_T b).ne
      rw [r,mul_neg,← T_add,c,T_zero]
    exact ⟨u,by rw [link_bar,u,map_neg,invert_T,show -a=b by omega],by omega⟩
  have v := congrArg sq r
  rw [sq_shift,sq_shift,sq,sq,← link_bar,show invert base=base by
    rw [base,map_add,map_one,bar_S]] at v
  exact False.elim (e.cross.ne (by rw [minor,v,sub_self]))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

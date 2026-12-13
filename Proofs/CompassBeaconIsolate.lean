import Proofs.CompassBeaconRank

/-! Project a two-block relation onto the quotient by the first two poles. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y z g h : F2} {k l m n : ℤ}

theorem cut_slide (x y z : F2) (m : ℤ) (v : Vec) :
    base*(cut x y (move (square z^m) m v)-cut x y v)=
      ((T (6*m)-1)*read z v)*cut x y (point z) := by
  have u := congrArg (cut x y) (slide_power z m v)
  simpa only [map_smul,map_sub,smul_eq_mul] using u

theorem isolate (s : area x y z≠0) (a : Travel x y g k) (b : Travel x y h l)
    (e : X (g*square z^m*h)=X (square z^n)) (v : Vec) :
    (T (6*m)-1)*read z (move h l v)=(T (6*n)-1)*read z v := by
  have w := ((a.weight.mul (weight_power z m)).mul b.weight).unique (weight_power z n) e
  have u : move (g*square z^m*h) (k+m+l) v=move (square z^n) n v := by
    rw [move,move,e,w]
  rw [move_mul,move_mul] at u
  have t := congrArg (cut x y) u
  rw [a.cut_eq] at t
  apply mul_right_cancel₀ (cut_ne s)
  rw [← cut_slide,← cut_slide,t,b.cut_eq]

theorem isolate_exponent (s : area x y z≠0) (a : Travel x y g k) (b : Travel x y h l)
    (e : X (g*square z^m*h)=X (square z^n)) : m=n := by
  have t := isolate s a b e (point x)
  rw [move_point,read,dotProduct_smul] at t
  change (T (6*m)-1)*(T (2*l)*link z (h*x))=(T (6*n)-1)*link z x at t
  have u := congrArg (mom 1) t
  norm_num only [(moments_mul _ _).1,(moments_mul _ _).2,map_sub,link_at_one,
    mom_t,m_zero,m_one,pow_zero,pow_one] at u
  ring_nf at u
  omega

theorem isolate_middle (s : area x y z≠0) (a : Travel x y g k) (b : Travel x y h l)
    (p : m≠0) (e : X (g*square z^m*h)=X (square z^n)) : X h=X 1 := by
  have t := isolate_exponent s a b e
  subst n
  have u : (T (6*m):R)-1≠0 := by
    intro w
    have := congrArg (mom 1) (sub_eq_zero.mp w)
    rw [mom_t,pow_one,m_one] at this
    omega
  exact b.fixed_line (z:=z) (fun v => mul_left_cancel₀ u (isolate s a b e v))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

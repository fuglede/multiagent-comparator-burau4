import Proofs.CompassBeaconSlide

/-! The normalized movement is supported on two poles and shifts every first link moment uniformly. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y g h : F2} {k l : ℤ}

theorem base_value : mom 0 base= -1 := by norm_num [base,Sides.S,mom_t,m_zero]

theorem power_slope (x : F2) (k : ℤ) (z w : F2) :
    mom 1 (link z (square x^k*w))=mom 1 (link z w)-4*k := by
  have t := congrArg (read z) (slide_power x k (point w))
  rw [move_point] at t
  simp only [read,dotProduct_sub,dotProduct_smul,smul_eq_mul] at t
  change base*(T (2*k)*link z (square x^k*w)-link z w)=((T (6*k)-1)*link x w)*link z x at t
  have u := congrArg (mom 1) t
  norm_num only [(moments_mul _ _).1,(moments_mul _ _).2,map_sub,link_at_one,
    base_value,mom_t,m_zero,m_one,pow_zero,pow_one] at u
  ring_nf at u
  omega

structure Travel (x y g : F2) (k : ℤ) : Prop where
  weight : Weight g k
  slope : ∀ z w, mom 1 (link z (g*w))=mom 1 (link z w)-4*k
  plane : ∀ v, ∃ a b : R, base • (move g k v-v)=a • point x + b • point y

theorem travel_one (x y : F2) : Travel x y 1 0 :=
  ⟨weight_one,by simp,fun v => ⟨0,0,by simp [move_one]⟩⟩

theorem travel_power (x y : F2) (k : ℤ) : Travel x y (square x^k) k :=
  ⟨weight_power x k,power_slope x k,fun v => ⟨(T (6*k)-1)*read x v,0,by rw [zero_smul,add_zero]; exact slide_power x k v⟩⟩

theorem Travel.flip (a : Travel x y g k) : Travel y x g k := by
  refine ⟨a.weight,a.slope,fun v => ?_⟩
  obtain ⟨s,t,u⟩ := a.plane v
  exact ⟨t,s,by rw [add_comm]; exact u⟩

theorem Travel.mul (a : Travel x y g k) (b : Travel x y h l) : Travel x y (g*h) (k+l) := by
  refine ⟨a.weight.mul b.weight,?_,?_⟩
  · intro z w; rw [mul_assoc,a.slope,b.slope]; omega
  intro v
  obtain ⟨s,t,u⟩ := a.plane (move h l v)
  obtain ⟨p,q,r⟩ := b.plane v
  refine ⟨s+p,t+q,?_⟩
  rw [move_mul,add_smul,add_smul,add_add_add_comm,← u,← r,← smul_add,sub_add_sub_cancel]



theorem travel_pair (x y w : F2) : ∃ k, Travel x y (pair x y w) k := by
  obtain ⟨i,j,n,t⟩ := build (fun d => if d then y else x) w
  unfold pair
  generalize word _ w=g at *
  induction t with
  | start => exact ⟨_,travel_one _ _⟩
  | @step j g k n a u ih =>
    obtain ⟨l,p⟩ := ih
    cases j
    · exact ⟨_,(travel_power x y k).mul p⟩
    exact ⟨_,(travel_power y x k).flip.mul p⟩

theorem base_ne : base≠0 := (show Col.Peak base 1 from base_ends.hi).ne

theorem Travel.cut_eq (a : Travel x y g k) (v : Vec) : cut x y (move g k v)=cut x y v := by
  obtain ⟨s,t,u⟩ := a.plane v
  have e := congrArg (cut x y) u
  simp only [map_smul,map_add,map_sub,cut_left,cut_right,mul_zero,add_zero,smul_eq_mul] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left base_ne)

theorem Travel.still (a : Travel x y g k) (z : F2)
    (e : ∀ v, read z (move g k v)=read z v) : k=0 := by
  have t := e (point x)
  rw [move_point,read,dotProduct_smul] at t
  change T (2*k)*link z (g*x)=link z x at t
  have u := congrArg (mom 1) t
  rw [(moments_mul _ _).2,mom_t,mom_t,link_at_one,a.slope,pow_one,pow_zero] at u
  omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

import Proofs.CompassFlankStrip

/-! The trivial last column forces equal faces, then the line exponent vanishes. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem equal_faces {d e : Bool} {u : F2} (h : u ∈ H) (g : last (middle d e u)=seed) :
    d=e := by
  have v : value (X u) = 1 := (vertex_of_mem h).base
  have he : value (middle d e u) 2 2 = 1 := by
    change mom 0 (middle d e u 2 2) = 1
    rw [show middle d e u 2 2 = 1 from congrArg Prod.snd g,m_zero]
  rw [middle,value_mul,value_mul,v,one_mul] at he
  cases d <;> cases e <;> try rfl
  all_goals simp [rot,value_one] at he
  all_goals change mom 0 P=1 at he; rw [massP] at he; contradiction

theorem zero_line {m k : ℤ} (hk : k≠0) (a : Reach (through seed m k (-k))) :
    T m = (1:R) := by
  have t := reach_zero a (by simp [through,seed])
  change jump k*(T m*corner (-k))+bottom k*(jump (-k)*1) = 0 at t
  rw [bottom,mul_one,mul_right_comm (T k),jump_neg] at t
  have h : corner (-k)≠0 := by
    obtain ⟨_,u⟩ := corner_top (neg_ne_zero.mpr hk)
    intro e
    apply u.nz
    rw [← u.first,e]; simp
  apply mul_left_cancel₀ (mul_ne_zero (jump_ne hk) h)
  linear_combination t

theorem middle_trace (d : Bool) (u : F2) :
    (middle d d u).trace = (X u).trace ∧ (middle d d u).det = 1 := by
  have h : rot d*rot d=1 := by
    cases d
    · simp [rot]
    · exact refl_sq
  constructor
  · rw [middle,Matrix.trace_mul_comm,mul_assoc,h,mul_one]
  · rw [middle,det_mul,det_mul,det_X,one_mul,← det_mul,h,det_one]

theorem trivial_middle {d : Bool} {u : F2} {m : ℤ} (h : u ∈ H) (e : Index u m)
    (t : T (-m)=(1:R)) (a : last (middle d d u)=seed) : u=1 := by
  have v := axial_middle h e d d
  have h₁ : middle d d u 1 2 = 0 := congrArg Prod.fst a
  have h₂ : middle d d u 2 2 = 1 := congrArg Prod.snd a
  obtain ⟨p,q⟩ := middle_trace d u
  simp [Matrix.det_fin_three,v.line,t,v.top.1,v.top.2,h₁,h₂] at q
  apply inj_H h H.one_mem
  rw [map_one]
  apply trace_test
  rw [← p,Matrix.trace_fin_three,v.line,t,q,h₂]
  norm_num

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank

import Proofs.CompassFlankTrack

/-! Both ends of the second coordinate have a nonzero neighboring coefficient. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def dual (p : Coord) : Coord := (T (-1)*invert p.1,invert p.2)

theorem dual_step (p : Coord) : dual (mirror p) = mirror (dual p) := by
  have hb : T (-1) * invert (B 0) = B 0 := by
    simp only [B,bar_S,map_mul,map_add,map_one,invert_T,neg_neg,T_zero,one_mul]
    rw [mul_left_comm,mul_add,mul_one,← T_add,neg_add_cancel,T_zero,add_comm]
  have hc : invert (C' 0) = C' 0 * T (-1) := by
    simp only [C',neg_zero,T_zero,mul_one,map_add,map_one,invert_T]
    rw [add_mul,one_mul,← T_add,add_neg_cancel,T_zero,add_comm]
  apply Prod.ext <;> simp only [dual,mirror,map_add,map_mul,map_neg,bar_P,hc]
  · linear_combination invert p.2*hb
  · ring

theorem Track.dual_track {p : Coord} (h : Track p) : Track (dual p) := by
  induction h with
  | start => simpa [dual,seed] using Track.start
  | @move p i _ ih =>
    rw [show dual (turn i p) = turn (-i) (dual p) by
      simp only [dual,turn,map_mul,invert_T,mul_left_comm]]
    exact ih.move _
  | flip _ ih => rw [dual_step]; exact ih.flip

def Edge (f : R) := ∃ i a k : ℤ, Top f i a k ∧ 0 < k

theorem Track.edges {p : Coord} (h : Track p) (e : p≠seed) :
    p.1≠0 ∧ width p.1=width p.2+1 ∧ Edge p.2 := by
  obtain h|⟨i,q,a,rfl⟩ := h.form
  · contradiction
  obtain ⟨_,_,u⟩ := a.width
  obtain ⟨_,b,c,_⟩ := measure_turn u i
  obtain ⟨_,_,_,g,_,t⟩ := a.high
  exact ⟨c,b,_,_,_,t,g⟩

theorem Track.both {p : Coord} (h : Track p) (e : p≠seed) :
    p.1≠0 ∧ width p.1=width p.2+1 ∧ Edge p.2 ∧ Edge (invert p.2) := by
  obtain ⟨a,b,c⟩ := h.edges e
  refine ⟨a,b,c,(h.dual_track.edges ?_).2.2⟩
  intro t
  have g : T (-1)*invert p.1 = 0 := congrArg Prod.fst t
  have u := (mul_eq_zero.mp g).resolve_left (Col.peak_T _).ne
  apply a
  have v := congrArg invert u
  simpa only [map_zero,show invert (invert p.1)=p.1 by ext i; simp [invert_apply]] using v

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank

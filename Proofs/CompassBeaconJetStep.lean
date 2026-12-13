import Proofs.CompassBeaconJet

/-! A positive power pays one unit of the adjacent ratio, a negative power gives strict growth. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y : F2} {v : Vec} {k l : ℤ}

theorem Jet.move (h : Jet x y v l) (u : k≠0) :
    ∃ m, Jet y x (act x k v) m ∧ Rise (height x y v) (height y x (act x k v)) l m k 1 := by
  obtain ⟨a,b,i,j,c,d,m,e,r,s,w⟩ := h
  have t := e.sum
  have p := (top_T (4*k)).mul r
  have q := (top_T (-2*k)).mul s
  rw [← scale x _ 4 (read_step x)] at p
  rw [← scale x _ (-2) (rest_step x y)] at q
  have A := e.powers.2.mul p
  have B := e.minor_top.mul p
  have C := (e.powers.1.mul q).neg
  rw [height,height,(leading_peak r).high_eq,e.high,e.flip.high]
  by_cases z : 0 < k
  · have f := leading_add A (leading_peak q).cap (by omega)
    rw [add_comm,← switch_first] at f
    have g := leading_add B (leading_peak C).cap (by omega)
    rw [← switch_second] at g
    have a' := leading_clear f
    have b' := leading_clear g
    rw [(leading_peak a').high_eq]
    refine ⟨_,⟨_,_,_,_,_,_,_,e.flip,a',b',.inr ⟨by omega,by omega⟩⟩,?_⟩
    exact ⟨by omega,by omega,by omega⟩
  have f := leading_add q (leading_peak A).cap (by omega)
  rw [← switch_first] at f
  have g := leading_add C (leading_peak B).cap (by omega)
  rw [add_comm,← switch_second] at g
  have a' := leading_clear f
  have b' := leading_clear g
  rw [(leading_peak a').high_eq]
  refine ⟨_,⟨_,_,_,_,_,_,_,e.flip,a',b',.inl ⟨by omega,by omega⟩⟩,?_⟩
  exact ⟨by omega,by omega,by omega⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

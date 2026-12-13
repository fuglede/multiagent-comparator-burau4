import Proofs.CompassFlankEither

/-! Count outside letters after deleting the entire vertex part of a word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem one_out {w : Walk} {i : ℤ} {d : Bool} (h : out w=[(i,d)]) :
    ¬ accepts (vec (Y w)) := by
  obtain ⟨hi,ho,v,t,rfl,hv,ht⟩ := first_out h
  rw [Y_append,Y_cons,← mul_assoc,accepts_both
    (show Y v ∈ H from ⟨v,hv,rfl⟩) (show Y t ∈ H from ⟨t,ht,rfl⟩)]
  intro a
  exact mul_ne_zero (Pole.sign_nonzero d) (ne_of_gt (Pole.costs hi ho).pos)
    ((correct_gen i (sign d)).test a).1

theorem two_out {w : Walk} {i j : ℤ} {d e : Bool} (hr : FreeGroup.IsReduced w)
    (h : out w=[(i,d),(j,e)]) (a : accepts (vec (Y w))) : ¬Nearest i ∧ ¬Nearest j := by
  have hn : Y w ∉ H := fun t => by have := (mem_iff hr).mp t; rw [h] at this; contradiction
  obtain ⟨hi,ho,v,t,rfl,hv,ht⟩ := first_out h
  obtain ⟨_,_,u,s,rfl,hu,hs⟩ := first_out ht
  have hm : Y u ∈ H := ⟨u,hu,rfl⟩
  have hp : Y v ∈ H := ⟨v,hv,rfl⟩
  have hq : Y s ∈ H := ⟨s,hs,rfl⟩
  simp only [Y_append,Y_cons] at a hn
  rw [← not_or]
  intro b
  have t := (either_iff (j:=j) (l:=sign e) hi ho b (Pole.sign_nonzero d) hm hp hq).mp
    (by simpa only [mul_assoc] using a)
  obtain ⟨rfl,f,g⟩ := t
  rw [g,one_mul,f,← gen_inv,mul_inv_cancel_left] at hn
  exact hn (H.mul_mem hp hq)

theorem three_out {w : Walk} {i j r : ℤ} {d e f : Bool}
    (h : out w=[(i,d),(j,e),(r,f)]) (a : accepts (vec (Y w))) :
    Pole.Pattern i (sign d) j (sign e) r (sign f) ∧
    (Pole.digit i (sign d) + (Pole.digit j (sign e) + Pole.digit r (sign f)))%6=0 := by
  obtain ⟨hi,ho,v,t,rfl,hv,ht⟩ := first_out h
  obtain ⟨hj,hp,u,s,rfl,hu,hs⟩ := first_out ht
  obtain ⟨hr,hq,y,z,rfl,hy,hz⟩ := first_out hs
  rw [Y_append,accepts_prefix (show Y v ∈ H from ⟨v,hv,rfl⟩)] at a
  have g : Pole.Spells [(i,sign d),(j,sign e),(r,sign f)]
      (Y ((i,d)::(u ++ (j,e)::(y ++ (r,f)::z)))) := by
    simpa only [Y_cons,Y_append,mul_assoc,mul_one] using Pole.Spells.step i (sign d)
      (show Y u ∈ H from ⟨u,hu,rfl⟩) (.step j (sign e) (show Y y ∈ H from ⟨y,hy,rfl⟩)
        (.step r (sign f) (show Y z ∈ H from ⟨z,hz,rfl⟩) .start))
  refine ⟨Pole.triple_pattern (Pole.costs hi ho) (Pole.costs hj hp) (Pole.costs hr hq)
    (Pole.sign_nonzero d) (Pole.sign_size d e) (Pole.sign_size d f) g a,?_⟩
  simpa only [Pole.charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    Pole.shift_eq] using Pole.charge_zero g a

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank

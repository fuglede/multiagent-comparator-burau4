import Proofs.CompassFlankNearest

/-! The same unrestricted conclusion holds when the last label is the nearest one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem nearest_right {i j k l : ℤ} {u : F2}
    (hi : i≠0) (ho : i≠1) (hj : Nearest j) (hk : k≠0) (hu : u ∈ H)
    (a : accepts (vec (generator i k*u*generator j l))) : Nearest i := by
  unfold Nearest at *
  obtain ⟨p,M,_,_,v⟩ := Pole.middle hi ho (by omega) (by omega) hu a
  rcases v with ⟨_,_,h⟩|⟨r,s,h,_⟩
  · have t := Pole.even_key hi ho hk p h
    rw [Pole.key_eq,Pole.key_eq] at t
    rcases Pole.signs M with z|z <;> rw [z] at t <;> split_ifs at t <;> omega
  · have t : Pole.Spells [(i,k),(j,l)] (generator i k*u*generator j l) := by
      simpa only [mul_one] using Pole.Spells.step i k hu (.step j l H.one_mem .start)
    have f := Pole.charge_zero t a
    simp only [Pole.charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      Pole.shift_eq] at f
    have e : i/2=j/2 ∨ i/2= -(j/2) := by
      rcases Pole.signs M with z|z <;> rw [z] at h <;> simp only [one_mul,neg_one_mul] at h <;> omega
    rw [add_comm] at f
    have := Pole.odd_keys (by omega) s r e f
    omega

theorem either_iff {i j k l : ℤ} {u v t : F2}
    (hi : i≠0) (ho : i≠1) (he : Nearest i ∨ Nearest j)
    (hk : k≠0) (hu : u ∈ H) (hv : v ∈ H) (ht : t ∈ H) :
    accepts (vec (v*(generator i k*u*generator j l)*t)) ↔ j=i ∧ l= -k ∧ u=1 := by
  rw [accepts_both hv ht]
  constructor
  · intro a
    have h := he.elim id fun hj => nearest_right hi ho hj hk hu a
    exact (nearest_iff h hk hu).mp a
  · rintro ⟨rfl,rfl,rfl⟩
    rw [mul_one]
    exact (opposite hi ho hk).mpr rfl

theorem no_bridge {w : Walk} (h : Outer w) (a : accepts (vec (Y w)))
    {i j k l : ℤ} {u : F2} (hi : i≠0) (ho : i≠1) (he : Nearest i ∨ Nearest j)
    (hk : k≠0) (hu : u ∈ H) : Y w ≠ generator i k*u*generator j l := by
  intro e
  have t := a
  rw [e] at t
  have g := he.elim id fun hj => nearest_right hi ho hj hk hu t
  obtain ⟨_,_,rfl⟩ := (nearest_iff g hk hu).mp t
  rw [mul_one] at e
  exact Pole.no_pair h a i j k l hi ho hk e

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank

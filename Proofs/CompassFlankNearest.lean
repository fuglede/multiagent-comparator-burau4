import Proofs.CompassFlankTrivial

/-! All exponents and all intervening vertex words at either nearest outside level. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem nearest_match {i j k l : ℤ} {u : F2}
    (hi : i= -1 ∨ i=2) (hk : k≠0) (hu : u ∈ H)
    (a : accepts (vec (generator i k*u*generator j l))) :
    (j=i ∨ j=1-i) ∧ l= -k := by
  have ha : i≠0 ∧ i≠1 := by omega
  obtain ⟨_,_,e⟩ := inner_correct hu
  have p := (bridge_test e a).1
  simp only [bridge,combine,entry,innerStats,add_zero] at p
  have hn := ne_of_gt (Pole.costs ha.1 ha.2).pos
  have hz : penalty j ≠ 0 := by
    intro ht
    rw [ht,mul_zero,add_zero] at p
    exact mul_ne_zero hk hn p
  have hj : j ≠ 0 ∧ j ≠ 1 := by unfold penalty at hz; simp at hz; omega
  have g : j=i ∨ j=1-i := by
    obtain ⟨_,M,_,_,v⟩ := Pole.middle ha.1 ha.2 hj.1 hj.2 hu a
    rcases v with ⟨_,_,h⟩|⟨r,s,h,_⟩
    · have t := Pole.even_key ha.1 ha.2 hk p h
      rw [Pole.key_eq,Pole.key_eq] at t
      rcases Pole.signs M with z|z <;> rw [z] at t <;> split_ifs at t <;> omega
    · have t : Pole.Spells [(i,k),(j,l)] (generator i k*u*generator j l) := by
        simpa only [mul_one] using Pole.Spells.step i k hu (.step j l H.one_mem .start)
      have f := Pole.charge_zero t a
      simp only [Pole.charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        Pole.shift_eq] at f
      apply Pole.odd_keys (by omega) r s _ f
      rcases Pole.signs M with z|z <;> rw [z] at h <;> simp only [one_mul,neg_one_mul] at h <;> omega
  have ht : penalty j = penalty i := by
    rcases g with t|t <;> rw [t]; unfold penalty; ring
  rw [ht] at p
  exact ⟨g,by apply mul_right_cancel₀ hn; linear_combination p⟩

theorem nearest_faces {d e : Bool} {k : ℤ} {u : F2} (hk : k≠0) (hu : u ∈ H)
    (a : accepts (vec (generator (face d) k*u*generator (face e) (-k)))) :
    d=e ∧ u=1 := by
  obtain ⟨m,h⟩ := scalar (vertex_of_mem hu)
  have f := strip hu h a
  have ht : signed d k≠0 := by unfold signed; split <;> omega
  have hl : Pole.Signed (signed d k) (signed e (-k)) := by
    unfold Pole.Signed signed; split_ifs <;> omega
  have t := through_seed (track_middle hu d e) ht hl f
  obtain rfl := equal_faces hu t
  rw [t,show signed d (-k)= -signed d k by cases d <;> simp [signed]] at f
  exact ⟨rfl,trivial_middle hu h (zero_line ht f) t⟩



def Nearest (i : ℤ) := i= -1 ∨ i=2

theorem Nearest.face_eq {i : ℤ} (h : Nearest i) : ∃ d : Bool, i=face d := by
  rcases h with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem nearest_iff {i j k l : ℤ} {u : F2}
    (hi : Nearest i) (hk : k≠0) (hu : u ∈ H) :
    accepts (vec (generator i k*u*generator j l)) ↔ j=i ∧ l= -k ∧ u=1 := by
  constructor
  · intro a
    obtain ⟨g,rfl⟩ := nearest_match hi hk hu a
    have hj : Nearest j := by unfold Nearest at *; omega
    obtain ⟨d,rfl⟩ := hi.face_eq
    obtain ⟨e,rfl⟩ := hj.face_eq
    obtain ⟨rfl,h⟩ := nearest_faces (d:=d) (e:=e) hk hu a
    exact ⟨rfl,rfl,h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rw [mul_one]
    unfold Nearest at hi
    exact (opposite (by omega) (by omega) hk).mpr rfl
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank

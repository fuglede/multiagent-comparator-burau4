import Proofs.CompassPoleDifferent

/-! At an external first power both labels and exponents are determined across any vertex word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem equal_keys {i j k l : ℤ} {u : F2} (hi : 2 ≤ i%6) (hk : k%6≠0)
    (hj : j≠0) (ho : j≠1) (hu : u ∈ H)
    (a : accepts (vec (generator i k*u*generator j l))) :
    j=i ∨ j=1-i := by
  obtain ⟨p,M,b,hm,e⟩ := middle (by omega) (by omega) hj ho hu a
  have t : Spells [(i,k),(j,l)] (generator i k*u*generator j l) := by
    simpa only [mul_one] using Spells.step i k hu (.step j l H.one_mem .start)
  have f := charge_zero t a
  simp only [charge,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,shift_eq] at f
  rcases e with ⟨r,s,h⟩|⟨r,s,h,_⟩
  · have g := even_key (by omega) (by omega) (by omega) p h
    rcases signs M with u'|u'
    · rw [u',one_mul] at g
      exact same_key g
    rw [u',neg_one_mul] at g
    obtain ⟨z,w,v,b⟩ := different_keys hi hk g r s p f
    have hm' : M%2=1 := by unfold parity at u'; split at u' <;> omega
    exfalso
    apply odd_no (tag_gen _ _) (tag_gen _ _) (external_gen hi (by omega) _)
      (external_gen (by omega) (by omega) _) (third_mark z w v b) hu hm hm'
    rwa [gen_inv,neg_neg]
  · apply odd_keys hi r s _ f
    rcases signs M with u'|u' <;> rw [u'] at h <;> simp only [one_mul,neg_one_mul] at h <;> omega

theorem exterior_pair {i j k l : ℤ} {u : F2} (hi : 2 ≤ i%6) (hk : k%6≠0)
    (hu : u ∈ H) (a : accepts (vec (generator i k*u*generator j l))) :
    j=i ∧ l= -k ∧ ∃ m : ℤ, Index u m ∧ m%2=0 ∧ Z u m = 1 := by
  obtain ⟨_,_,e⟩ := inner_correct hu
  have p := (bridge_test e a).1
  simp only [bridge,combine,entry,innerStats,add_zero] at p
  have hn := ne_of_gt (costs (i:=i) (by omega) (by omega)).pos
  have hz : penalty j ≠ 0 := by
    intro ht
    rw [ht,mul_zero,add_zero] at p
    exact mul_ne_zero (by omega : k≠0) hn p
  have hj : j ≠ 0 ∧ j ≠ 1 := by unfold penalty at hz; simp at hz; omega
  have ht : penalty j = penalty i := by
    rcases equal_keys hi hk hj.1 hj.2 hu a with g|g <;> rw [g]; unfold penalty; ring
  rw [ht] at p
  have h : l= -k := by apply mul_right_cancel₀ hn; linear_combination p
  subst l
  obtain ⟨rfl,q⟩ := opposite_matrix hi hk hu a
  exact ⟨rfl,rfl,q⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole

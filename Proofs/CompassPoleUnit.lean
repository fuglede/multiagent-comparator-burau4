import Proofs.CompassPoleSingle

/-! The sign specialization forces unit exponents in the reflected case. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

theorem odd_data {d l : ℤ} (hd : d=0 ∨ d=1) (hl : parity l = -1) :
    ∃ M b : ℤ, Signed l M ∧ (b=0 ∨ b= -1) ∧ datum d l = insideData (-1) M b := by
  rcases hd with rfl|rfl
  · refine ⟨l,0,.inl rfl,.inl rfl,?_⟩
    norm_num [datum,block,insideData,hl,rate]
  · refine ⟨-l,-1,.inr rfl,.inr rfl,?_⟩
    norm_num [datum,block,insideData,hl,rate]

theorem single_unit {i d k l : ℤ} (hi : i ≠ 0) (ho : i ≠ 1)
    (hd : d=0 ∨ d=1) (hl : Signed k l) (hk : parity k= -1)
    (a : accepts (vec (generator i k*generator d l*generator (1-i) (-k)))) :
    k=1 ∨ k= -1 := by
  have t := (((reads_gen _ _).mul (reads_gen _ _)).mul (reads_gen _ _)).check a
  obtain ⟨M,b,hM,hb,he⟩ := odd_data hd ((parity_eq hl).trans hk)
  rw [he] at t
  rcases options (by omega) (by omega) (.inr rfl) t with ⟨h,_⟩|⟨_,_,_,h⟩
  · omega
  have hr : rate (1-i) (-k) = rate i k := by
    unfold rate
    rw [show (1-i)%2 = 1-i%2 by omega]; ring
  rw [EqualSize,hr,show (1-i)%2 = 1-i%2 by omega,rate] at h
  rcases (crossing i).tag with e|e <;> rw [e] at h <;> unfold Signed at * <;> omega

theorem single_bound {i k l : ℤ} (hi : i ≠ 0) (ho : i ≠ 1) (hl : Signed k l)
    (hk : k=1 ∨ k= -1) (h : 2*i-1 ∣ 9*l) :
    i= -4 ∨ i= -1 ∨ i=2 ∨ i=5 := by
  have h9 : |2*i-1| ∣ 9 := by
    rw [abs_dvd]
    rcases hl with rfl|rfl <;> rcases hk with rfl|rfl <;> simpa using h
  have := abs_le.mp <| Int.le_of_dvd (by decide : (0:ℤ)<9) h9
  have hu : -4 ≤ i := by omega
  have hv : i ≤ 5 := by omega
  interval_cases i <;> first | omega | norm_num at h9

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole

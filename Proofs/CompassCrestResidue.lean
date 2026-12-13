import Proofs.CompassCrestSpaced

/-! At alternating crossings the lag and the leading sign transform together modulo m. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

def Phase (m d a b : ℤ) :=
  (m ∣ d-1 ∧ a*b<0) ∨ (m ∣ d+1 ∧ 0<a*b)

def Lane (m : ℤ) (v : Col) := ∃ h a, Face v h a ∧
  (v.y=0 ∨ ∃ i b, Mark v.y i b ∧ i<h ∧ Phase m (h-i) a b)

variable {v : Col} {m i h a b k : ℤ}

theorem Phase.ne (p : Phase m i a b) : b≠0 := by
  intro t
  simp [Phase,t] at p

theorem Phase.one (m : ℤ) (ha : a≠0) : Phase m 1 a (-a) := by
  left
  exact ⟨by simp,by rw [mul_neg,neg_lt_zero]; exact mul_self_pos.mpr ha⟩

theorem Phase.flip (p : Phase m i a b) (t : m ∣ k) : Phase m (k-i) b (-a) := by
  unfold Phase
  rw [mul_neg,mul_comm b a]
  rcases p with ⟨u,s⟩|⟨u,s⟩
  · right
    rw [show k-i+1=k-(i-1) by omega]
    exact ⟨dvd_sub t u,by omega⟩
  · left
    rw [show k-i-1=k-(i+1) by omega]
    exact ⟨dvd_sub t u,by omega⟩

theorem Phase.tie (p : Phase m i a b) (t : m ∣ k) (hm : 3 ≤ m) (e : i+1=k) :
    0 < a*b := by
  rcases p with ⟨u,s⟩|⟨_,s⟩
  · have hh : m ∣ 2 := by rw [show (2:ℤ)=k-(i-1) by omega]; exact dvd_sub t u
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) hh
    omega
  · exact s

theorem Lane.live (l : Lane m v) : Live v := by
  obtain ⟨h,a,f,r⟩ := l
  refine ⟨_,_,f,?_⟩
  rcases r with e|⟨i,b,z,h',_⟩
  · rw [e]; exact cap_zero _
  · exact z.cap.mono (by omega)

theorem Live.lane (s : Live v) (m : ℤ) : Lane m (Col.step v) := by
  obtain ⟨h,_,f,y⟩ := s
  refine ⟨_,_,f.next y,.inr ⟨_,_,f.x,by omega,?_⟩⟩
  rw [show h+1-h=1 by omega]
  exact Phase.one _ f.ne

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest

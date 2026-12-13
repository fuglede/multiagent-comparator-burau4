import Proofs.CompassBeaconHeight

/-! Forward and backward height gains total at least six per letter. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y u v s t g h : F2} {a b d k p q r : ℤ}

def Gain (x y u v : F2) (g : F2) (p : ℤ) :=
  ∀ z, Tight x y z → Tight u v (X g *ᵥ z) ∧ height x y z+p≤height u v (X g *ᵥ z)

theorem Gain.mul (f : Gain x y u v g p) (e : Gain u v s t h q) :
    Gain x y s t (h*g) (p+q) := by
  intro z a
  obtain ⟨l,w⟩ := f z a
  obtain ⟨m,r⟩ := e _ l
  rw [X_mul,← mulVec_mulVec]
  exact ⟨m,by omega⟩

theorem gain_one (x y : F2) : Gain x y x y 1 0 := by
  intro z t
  rw [X_one,one_mulVec,add_zero]
  exact ⟨t,le_rfl⟩

def cost (k : ℤ) := if 0 < k then 6*k else 0

theorem Edge.gain (e : Edge x y a b d) (n : k≠0) :
    Gain x y y x (square x^k) (cost k) := by
  intro z t
  obtain ⟨i,j,r,s,h⟩ := t
  rw [e.out.high_eq,e.back.high_eq,e.cross.high_eq] at h
  have l := e.lower
  have w := e.upper
  obtain ⟨c,m⟩ := e.nonneg
  have p := r.shift (4*k)
  have q := s.shift (-2*k)
  rw [← scale x _ 4 (read_step x)] at p
  rw [← scale x _ (-2) (rest_step x y)] at q
  change Tight y x (act x k z) ∧ height x y z + cost k ≤ height y x (act x k z)
  rw [height,r.high_eq,e.back.high_eq,cost]
  split
  · obtain ⟨f,g⟩ := e.low p q (by omega)
    exact ⟨f,by omega⟩
  obtain ⟨f,g⟩ := e.high_side p q (by omega)
  exact ⟨f,by omega⟩

def Growth (x y u v g : F2) (r : ℤ) :=
  ∃ p q, Gain x y u v g p ∧ Gain v u y x g⁻¹ q ∧ r≤p+q

theorem Growth.mul (a : Growth x y u v g p) (b : Growth u v s t h q) :
    Growth x y s t (h*g) (p+q) := by
  obtain ⟨_,_,f,e,l⟩ := a
  obtain ⟨_,_,r,w,z⟩ := b
  rw [Growth,_root_.mul_inv_rev]
  exact ⟨_,_,f.mul r,w.mul e,by omega⟩

theorem growth_power (e : X (square x)≠X (square y)) (n : k≠0) :
    Growth x y y x (square x^k) 6 := by
  obtain ⟨_,_,_,t⟩ := edge e
  rw [Growth,← zpow_neg]
  refine ⟨_,_,t.gain n,t.gain (neg_ne_zero.mpr n),?_⟩
  unfold cost
  split_ifs <;> omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

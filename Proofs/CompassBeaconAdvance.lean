import Proofs.CompassBeaconJetStep

/-! Unify the ordinary degree estimate for wide links with the two-term estimate for narrow ones. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y : F2} {v : Vec} {a b d k l : ℤ}

def Wide (x y : F2) := ∃ a b d : ℤ, Edge x y a b d ∧ 2 < a+b ∧ d=a+b

theorem Wide.flip (h : Wide x y) : Wide y x := by
  obtain ⟨_,_,_,e,w,t⟩ := h
  exact ⟨_,_,_,e.flip,by omega,by omega⟩

theorem Wide.no_jet (h : Wide x y) (j : Jet x y v l) : False := by
  obtain ⟨a,b,d,e,w,t⟩ := h
  obtain ⟨i,p,_,_,_,_,_,s,_⟩ := j
  have := s.sum
  have := e.out.high_eq.symm.trans s.high
  have := e.back.high_eq.symm.trans s.flip.high
  omega

theorem Wide.move (h : Wide x y) (r : Tight x y v) (u : k≠0) :
    Tight y x (act x k v) ∧ Rise (height x y v) (height y x (act x k v)) 0 0 k 1 := by
  obtain ⟨a,b,d,e,w,t⟩ := h
  obtain ⟨i,j,r,s,h⟩ := r
  rw [e.out.high_eq,e.back.high_eq,e.cross.high_eq] at h
  have p := r.shift (4*k)
  have q := s.shift (-2*k)
  rw [← scale x _ 4 (read_step x)] at p
  rw [← scale x _ (-2) (rest_step x y)] at q
  rw [height,r.high_eq,e.back.high_eq]
  by_cases z : 0 < k
  · obtain ⟨f,g⟩ := e.low p q (by omega)
    exact ⟨f,by omega,by omega,by omega⟩
  obtain ⟨f,g⟩ := e.high_side p q (by omega)
  exact ⟨f,by omega,by omega,by omega⟩

def Track (x y : F2) (v : Vec) (l : ℤ) :=
  (Wide x y ∧ Tight x y v ∧ l=0) ∨ Jet x y v l

theorem Track.start (s : X (square x)≠X (square y)) : Track x y (point y) 0 := by
  obtain ⟨_,_,_,e⟩ := edge s
  rcases e.divide with t|t
  · exact .inr t.start
  exact .inl ⟨⟨_,_,_,e,t⟩,e.init,rfl⟩

theorem Track.move (h : Track x y v l) (u : k≠0) :
    ∃ m, Track y x (act x k v) m ∧ Rise (height x y v) (height y x (act x k v)) l m k 1 := by
  rcases h with ⟨w,t,rfl⟩|j
  · have a := w.move t u
    exact ⟨0,.inl ⟨w.flip,a.1,rfl⟩,a.2⟩
  obtain ⟨m,a,b⟩ := j.move u
  exact ⟨m,.inr a,b⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

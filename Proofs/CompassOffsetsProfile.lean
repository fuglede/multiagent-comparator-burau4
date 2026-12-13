import Proofs.CompassResolveCut

/-! Two degree differences per Laurent end are sufficient to take the next step. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section


structure Profile where
  rise : ℤ
  fall : ℤ
  deriving DecidableEq, Repr

def ready (a : Profile) : Prop := 3≤a.rise ∧ 1≤a.fall
instance (a : Profile) : Decidable (ready a) := by unfold ready; infer_instance

def records (a : Profile) (v : Col) := ∃ p f m,
  Col.Peak (Col.plus v) p ∧ Col.Peak (Col.flat v) f ∧ Col.Peak (Col.minus v) m ∧
  a.rise=p-f ∧ a.fall=f-m

def grow (n : ℕ) (a : Profile) : Profile := ⟨n+a.rise,n+a.fall⟩

variable {v w : Col} {p f m i j k l : ℤ} {d : Bool} {n : ℕ} {a : Profile}

theorem certify (u : Col.Peak (Col.plus v) p) (e : Col.Peak (Col.flat v) f)
    (b : Col.Peak (Col.minus v) m) (r : i=p-f) (s : j=f-m) :
    records ⟨i,j⟩ v := ⟨_,_,_,u,e,b,r,s⟩

theorem records.run (h : records a v) (n : ℕ) : records (grow n a) (Col.run n v) := by
  obtain ⟨_,_,_,u,e,b,r,s⟩ := h
  unfold records
  rw [plus_run,flat_run,minus_run]
  exact ⟨_,_,_,u.shift _,e,b.shift _,by simp only [grow]; omega,by simp only [grow]; omega⟩

theorem records.data (h : records a v) (t : ready a) :
    ∃ p f m, Resolve.Gap v p f ∧ Col.Peak (Col.minus v) m ∧
    a.rise=p-f ∧ a.fall=f-m := by
  obtain ⟨_,_,_,u,e,b,r,s⟩ := h
  unfold ready at t
  exact ⟨_,_,_,⟨u,e,b.cap.mono (by omega),by omega⟩,b,r,s⟩

theorem records.strong (h : records a v) (t : ready a) : StrongAt v := by
  obtain ⟨_,_,_,u,_⟩ := h.data t
  exact ⟨_,_,u⟩

def seed (n : ℕ) := grow n ⟨1,0⟩

theorem start (n : ℕ) : records (seed n) (Col.run n Gate.origin) := by
  apply records.run
  have t : Col.Peak (Col.plus Gate.origin) 1 := by
    simpa [Gate.origin,Col.plus,Resolve.weight] using weight_peak
  exact certify t origin_flat origin_minus rfl rfl

theorem start_dual (n : ℕ) : records (seed n) (Col.run n Gate.origin.dual) := by
  apply records.run
  have t : Col.Peak (Col.plus Gate.origin.dual) 2 := by
    simpa [Gate.origin,Col.plus,Col.dual,Resolve.weight] using weight_peak.mul (peak_T 1)
  have u : Col.Peak (Col.flat Gate.origin.dual) 1 := by
    simpa [Col.flat,Col.dual,Gate.origin] using origin_flat.mul (peak_T 1)
  have w : Col.Peak (Col.minus Gate.origin.dual) 1 := by
    simpa [Col.minus,Col.dual,Gate.origin] using origin_minus.mul (peak_T 1)
  exact certify t u w rfl rfl

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Offsets

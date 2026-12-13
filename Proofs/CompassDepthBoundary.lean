import Proofs.CompassDepthCheck

/-! Examples on either side of the four-term cutoff, with both signs represented twice. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation
noncomputable section

def sample (n : ℕ) : Walk := (1,true)::(1,true)::powerTail (0,false) n

theorem four_match :
    compute false (1,true) ((1,true)::powerTail (0,false) 4)=some ⟨1,4⟩ ∧
    passes false (sample 4)=true ∧ Leading.passes false (sample 4)=false := by decide

theorem five_match :
    compute false (1,true) ((1,true)::powerTail (0,false) 5)=some ⟨1,5⟩ ∧
    passes false (sample 5)=false := by decide

theorem sample_unique {w : Walk} (a : succeeds false w=true)
    (e : output (Y (sample 4))=output (Y w)) : sample 4=w :=
  unique four_match.2.1 a e

theorem sample_straight :
    Continuation.options false (0,true) (0,true) (1,true) ((1,true)::powerTail (0,false) 4) := by
  left
  exact ⟨rfl,by decide,(exact_depth (p:=(0,true)) four_match.1 rfl (by decide)).mpr ⟨by decide,by decide⟩⟩



theorem sample_two_decreases :
    let v := sample 4
    let p : Parity.Letter := (0,true)
    height false (p::p::v)<height false (p::v) ∧ height false (p::v)<height false v := by
  let w := (1,true)::powerTail (0,false) 4
  let q : Parity.Letter := (1,true)
  let p : Parity.Letter := (0,true)
  obtain ⟨t,a⟩ := result four_match.1
  have d : height false (p::q::w)<height false (q::w) :=
    (exact_fall (p:=p) four_match.1 rfl).mpr ⟨by decide,by decide⟩
  have r : FreeGroup.IsReduced (p::p::q::w) :=
    FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl,
      FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl,succeeds_reduced a.success⟩⟩
  exact ⟨(LocalShape.classify t r a.higher d).mpr sample_straight,d⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.DepthScan

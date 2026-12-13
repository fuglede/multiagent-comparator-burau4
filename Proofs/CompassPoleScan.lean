import Proofs.CompassPoleData

/-! The sign test on words and the three effective parameters of a middle vertex factor. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def blank : Data := ⟨1,0,0,0,0,0⟩

theorem reads_one : Reads 1 blank := by
  obtain ⟨a,b,c⟩ := neutral
  constructor
  · rw [a]; ext i j; fin_cases i <;> fin_cases j <;> decide
  all_goals simp [b,firstM,blank,quad,X_one]

def collectData : Walk → Data
  | [] => blank
  | (i,d)::l => join (datum i (sign d)) (collectData l)

theorem reads_word (w : Walk) : Reads (Y w) (collectData w) := by
  induction w with
  | nil => rw [show Y []=1 from map_one exchange]; exact reads_one
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    rw [Y_cons,collectData]
    exact (reads_gen _ _).mul ih

theorem word_test {w : Walk} (h : accepts (vec (Y w))) : viable (collectData w) :=
  (reads_word w).check h

def insideData (e M b : ℤ) : Data := ⟨e,-M*e,4*b,0,0,0⟩

theorem vertex_data {u : F2} (h : u ∈ H) :
    ∃ M b : ℤ, X u 0 0 = T (-M) ∧ Reads u (insideData (parity M) M b) := by
  obtain ⟨w,hw,rfl⟩ := h
  have v := vertex_of_mem (show Y w ∈ H from ⟨_,hw,rfl⟩)
  obtain ⟨m,n,e,other⟩ := v.data
  let M := m-n
  rw [show -m+n = -M by unfold M; omega] at e
  have h4 : 4 ∣ (collectData w).u := by
    clear e v M hw other
    induction w with
    | nil => exact dvd_zero _
    | cons p w ih =>
      obtain ⟨i,d⟩ := p
      rw [collectData,join]
      apply dvd_add _ (dvd_mul_of_dvd_right ih _)
      cases d <;> simp [datum,block,sign,parity] <;> omega
  obtain ⟨b,hb⟩ := h4
  have r := reads_word w
  have he : (collectData w).e = parity M := by
    have a : alt 0 (X (Y w) 0 0) = (collectData w).e :=
      congrArg (fun A : Mat => A 0 0) r.base
    rw [e,alt_T,parity_neg,pow_zero,mul_one] at a
    exact a.symm
  refine ⟨M,b,e,r.base.trans (by rw [he]; rfl),?_,r.right.trans hb,?_,r.mid,r.last,r.row,?_,?_⟩
  · simp [linear,e,alt_T,parity_neg,insideData,mul_comm]
  · simp [linear,v.side.2,insideData]
  · simp [quad,v.side.1,insideData]
  · simp [quad,v.side.2,insideData]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Pole

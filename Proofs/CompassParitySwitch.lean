import Proofs.CompassParityStraight

/-! A reversal changes the sign rule only at a negative even displacement. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

def newTag (d : Bool) (k t : ℤ) := if d && decide (k<0) then t+k+1 else t

def permit (d : Bool) (k t : ℤ) : Prop := if d then k≠0 else 2 ∣ k-t

variable {v : Col} {h t k : ℤ} {d : Bool}

theorem Signed.switch (s : Signed v h t) (e : k≠0) :
    ∃ j, h < j ∧ Signed (Col.step (pivot true k v)) j (newTag true k t) := by
  obtain ⟨a,f,z⟩ := s
  rcases lt_or_gt_of_ne e with q|q
  · have g := Crest.lower (v:=pivot true k v) ((f.x.shift k).cap.mono (by omega)) f.c f.ne
    refine ⟨_,by omega,_,g,?_⟩
    rcases z with z|⟨i,b,y,p⟩
    · exact .inl (by change T (-k)*v.y=0; rw [z,mul_zero])
    exact .inr ⟨_,_,y.shift (-k),by rw [show newTag true k t=t+k+1 by simp [newTag,q]]; omega⟩
  have g := higher (v:=pivot true k v) (f.x.shift k) f.c (neg_ne_zero.mpr f.ne) (by omega)
  refine ⟨_,by omega,_,g,?_⟩
  rcases z with z|⟨i,b,y,p⟩
  · exact .inl (by change T (-k)*v.y=0; rw [z,mul_zero])
  refine .inr ⟨_,_,y.shift (-k),?_⟩
  rw [neg_mul,show newTag true k t=t by simp [newTag,not_lt.mpr q.le]]
  omega

theorem Signed.move (s : Signed v h t) (e : permit d k t) :
    ∃ j, h < j ∧ Signed (Col.step (pivot d k v)) j (newTag d k t) := by
  cases d
  · exact s.straight e
  exact s.switch e

theorem Signed.congr {u : ℤ} (s : Signed v h t) (e : 2 ∣ t-u) : Signed v h u := by
  obtain ⟨a,f,z|⟨i,b,y,p⟩⟩ := s
  · exact ⟨_,f,.inl z⟩
  exact ⟨_,f,.inr ⟨_,_,y,by omega⟩⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

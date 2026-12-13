import Proofs.CompassBalanceCuts

/-! The parity of a relative degree controls the sign of a tie, even when the copied entry is ahead. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

def Signed (v : Col) (h t : ℤ) := ∃ a, Face v h a ∧
  (v.y=0 ∨ ∃ i b, Mark v.y i b ∧
    ((2 ∣ i-h-t ∧ 0 < a*b) ∨ (¬2 ∣ i-h-t ∧ a*b < 0)))

variable {v : Col} {h i t a b k : ℤ}

theorem Signed.level (s : Signed v h t) : LevelAt v h := by
  obtain ⟨_,f,_⟩ := s
  exact same_level f

theorem delayed (f : Face v h a) (e : 2 ∣ k-t)
    (u : Col.Cap (T k*v.y) (h-1)) :
    Signed (Col.step (pivot false k v)) (h+1) t := by
  have g := Crest.lower (v:=pivot false k v) u f.c f.ne
  refine ⟨_,g,.inr ⟨_,_,f.x.shift (-k),.inr ⟨by omega,?_⟩⟩⟩
  rw [mul_neg,neg_lt_zero]; exact mul_self_pos.mpr f.ne

theorem Signed.straight (s : Signed v h t) (e : 2 ∣ k-t) :
    ∃ j, h < j ∧ Signed (Col.step (pivot false k v)) j t := by
  obtain ⟨a,f,z|⟨i,b,y,p⟩⟩ := s
  · exact ⟨h+1,by omega,delayed f e (by rw [z,mul_zero]; exact cap_zero _)⟩
  have w := y.shift k
  rcases lt_trichotomy (k+i) h with q|q|q
  · exact ⟨h+1,by omega,delayed f e (w.cap.mono (by omega))⟩
  · rw [q] at w
    have r : 0 < a*b := by omega
    have g := face (v:=pivot false k v) w f.c (reinforce r)
    refine ⟨_,by omega,_,g,.inr ⟨_,_,f.x.shift (-k),.inr ⟨by omega,?_⟩⟩⟩
    rw [mul_neg,neg_lt_zero,add_mul,mul_comm b]
    exact add_pos (mul_self_pos.mpr f.ne) r
  have n : b≠0 := by intro m; rw [m,mul_zero] at p; omega
  have g := higher (v:=pivot false k v) w f.c n q
  refine ⟨_,by omega,_,g,.inr ⟨_,_,f.x.shift (-k),?_⟩⟩
  rw [mul_neg,mul_comm b]
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

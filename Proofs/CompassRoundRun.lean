import Proofs.CompassRoundMatrix

/-! The two-term formulas for powers bound the exponent error
of an arbitrarily long run independently of its length. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

theorem q_sixes (k : ℕ) :
    Compass.disc • pencil (List.replicate (6*k) false) = qPlane + scale6 k • qLine := by
  have he := q_triples (2*k)
  rw [← Nat.mul_assoc,show 3*2 = 6 by rfl,tripleScale,pow_mul,neg_sq,← pow_mul,← pow_mul,← Nat.mul_assoc] at he
  exact he

variable {A N D n m : ℕ}

theorem Near.sixes (h : Near A N D X X) (d : Bool)
    (hb : Band A N (6*D) (6*n) (6*m)) :
    NearM A N (8*D) (Compass.disc • pencil (List.replicate (6*n) d))
      (Compass.disc • pencil (List.replicate (6*m) d)) := by
  have hx : Near A N (6*D) (scale6 n) (scale6 m) := Near.powers hb
  obtain ⟨hp,hq⟩ := h.lines
  have hi := h.disc.scalar_one
  rw [show 8*D = 6*D + 2*D by omega]
  cases d
  · rw [q_sixes,q_sixes]
    exact ((hi.sub hq).weaken (by omega)).add (hx.smul hq)
  · change NearM _ _ _ (Compass.disc • pencil (extra n)) (Compass.disc • pencil (extra m))
    rw [split_power,split_power]
    exact (hp.weaken (by omega)).add (hx.smul (hi.sub hp))

theorem Near.run (h : Near A N D X X) (d : Bool)
    (hb : Band A N D n m) {r : ℕ} (hr : r < 6) :
    NearM A N (13*D) (Compass.disc • pencil (List.replicate (6*n+r) d))
      (Compass.disc • pencil (List.replicate (6*m+r) d)) := by
  have he : Band A N (6*D) (6*n) (6*m) := by
    unfold Band at *
    rw [mul_left_comm A,mul_left_comm N]
    omega
  rw [← List.replicate_append_replicate,← List.replicate_append_replicate,
    pencil_append,pencil_append,← smul_mul_assoc,← smul_mul_assoc]
  apply ((h.sixes d he).mul (h.power d r)).weaken
  have := Nat.mul_le_mul_right D (show r ≤ 5 by omega)
  omega

end
end Burau4.Compass

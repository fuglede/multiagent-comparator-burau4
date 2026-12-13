import Proofs.CompassContraction

/-! The height and all nine cleared matrix entries have a common
exponent error budget linear in the number of runs. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

variable {A N B : ℕ} {l r : Runs}

theorem Band.nearX (h : Band A N B 1 1) : Near A N B X X := by
  simpa using Near.powers h

theorem Band.weight (h : Band A N B 1 1) (hb : Track A N B l r) :
    Band A N (l.length*(22*B))
      ((writeRuns l).length + (writeRuns l).count true)
      ((writeRuns r).length + (writeRuns r).count true) := by
  induction hb with
  | nil => simp [Band,writeRuns]
  | @cons p q l r hp _ ht =>
    obtain ⟨d,n⟩ := p
    obtain ⟨e,m⟩ := q
    obtain ⟨rfl,he,hc⟩ := hp
    have hr := h.residue he hc
    have hs := ht.add hr
    have hu := hs.add hr
    unfold Band at hs hu ⊢
    rw [write_cons,write_cons,List.length_cons,Nat.succ_mul]
    cases d <;> simp [List.count_replicate,Nat.mul_add] at hs hu ⊢ <;> omega

theorem Band.height (h : Band A N B 1 1) (hb : Track A N B l r) (hc : Closed (writeRuns l)) :
    Band A N (l.length*(11*B)) (high (writeRuns l)) (high (writeRuns r)) := by
  have hw := h.weight hb
  have hd := hb.data.1.mpr hc
  have he (w : List Bool) (hc : Closed w) : w.length + w.count true = 3*high w := by
    unfold high
    unfold Closed at hc
    omega
  rw [he _ hc,he _ hd] at hw
  unfold Band at hw ⊢
  rw [mul_left_comm _ 3,mul_left_comm N 3,mul_left_comm l.length 22] at hw
  rw [mul_left_comm l.length 11]
  omega

theorem Band.matrix (h : Band A N B 1 1) (hb : Track A N B l r) :
    NearM A N (l.length*(13*B))
      (disc^l.length • pencil (writeRuns l)) (disc^l.length • pencil (writeRuns r)) := by
  induction hb with
  | nil => simp only [List.length_nil,pow_zero,one_smul]; exact NearM.one
  | @cons p q l r hp _ ht =>
    obtain ⟨d,n⟩ := p
    obtain ⟨e,m⟩ := q
    obtain ⟨rfl,he,hc⟩ := hp
    have hr := h.nearX.run d hc (Nat.mod_lt n (by decide : 0 < 6))
    dsimp only at he hr
    rw [Nat.div_add_mod,he,Nat.div_add_mod] at hr
    rw [write_cons,write_cons,List.length_cons,Nat.succ_mul,add_comm,pow_succ,
      pencil_append,pencil_append]
    simpa only [smul_mul_assoc,mul_smul_comm,← mul_smul] using hr.mul ht

theorem Band.target (h : Band A N B 1 1) (hb : Track A N B l r) (hc : Closed (writeRuns l)) :
    Near A N (l.length*(13*B))
      (disc^l.length * X^high (writeRuns l)) (disc^l.length * X^high (writeRuns r)) := by
  have hh (k : ℕ) : Near A N (k*(2*B)) (disc^k) (disc^k) := by
    induction k with
    | zero => rw [pow_zero]; exact .one
    | succ k ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul h.nearX.disc
  rw [show 13*B = 2*B+11*B by omega,mul_add]
  exact (hh l.length).mul (Near.powers (h.height hb hc))

end
end Burau4.Compass

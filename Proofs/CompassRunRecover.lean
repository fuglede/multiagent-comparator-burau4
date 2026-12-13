import Proofs.CompassRunSides

/-! Recover the exact length of any run in a return from both
fixed contexts, with no guess of a residue class. -/
namespace Burau4.Compass.OpenSlot
open Polynomial
noncomputable section

def slopeDegree (d : Bool) (A : PM) : ℤ :=
  ((rising d A).natDegree : ℤ) - (fixed d A).natDegree

def Regular (d : Bool) (A : PM) : Prop := rising d A ≠ 0 ∧ fixed d A ≠ 0

def recoverRun (l : List Bool) (d : Bool) (r : List Bool) : ℕ :=
  (slopeDegree d (leftSide l) - slopeDegree d (rightSide r)).toNat / 2

variable {l r : List Bool} {d : Bool} {n : ℕ} {A B : PM} {x y : ℤ[X]}

theorem Regular.projective (h : Regular d A) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : x • A = y • B) : slopeDegree d A = slopeDegree d B := by
  have hm := congrArg (rising d) he
  have hn := congrArg (fixed d) he
  rw [(ratio_smul _ _ _).1,(ratio_smul _ _ _).1] at hm
  rw [(ratio_smul _ _ _).2,(ratio_smul _ _ _).2] at hn
  have ha := pow_ne_zero 2 hx
  have hb := pow_ne_zero 2 hy
  have ht := mul_ne_zero ha h.1
  have hu := mul_ne_zero ha h.2
  rw [hm] at ht
  rw [hn] at hu
  have hi := congrArg natDegree hm
  have hj := congrArg natDegree hn
  rw [natDegree_mul ha h.1,natDegree_mul hb (right_ne_zero_of_mul ht)] at hi
  rw [natDegree_mul ha h.2,natDegree_mul hb (right_ne_zero_of_mul hu)] at hj
  unfold slopeDegree
  omega

theorem Regular.advance (h : Regular d A) (n : ℕ) :
    let B := pencil (List.replicate n d) * A
    Regular d B ∧ slopeDegree d B = slopeDegree d A + 2*n := by
  have hn := pow_ne_zero (2*n) (X_ne_zero (R := ℤ))
  dsimp only [Regular,slopeDegree]
  rw [(ratio_run _ _ _).1,(ratio_run _ _ _).2,natDegree_mul hn h.1,natDegree_X_pow]
  exact ⟨⟨mul_ne_zero hn h.1,h.2⟩,by omega⟩

theorem recover_run (h : Carries (run l d n r) true) (hs : size d (rightSide r) ≠ 0) :
    recoverRun l d r = n := by
  have hv : Regular d (rightSide r) := by
    have hh := pow_ne_zero 2 (read_right r d)
    cases d <;> simp [Regular,rising,fixed,hs,hh]
  obtain ⟨ha,hb⟩ := hv.advance n
  let w := run l d n r
  have hx : disc * (pencil l).det ≠ 0 := mul_ne_zero disc_ne (det_ne _)
  have hy : link w ≠ 0 := bridge_left_ne _ _
  have he : (disc * (pencil l).det) • (pencil (List.replicate n d) * rightSide r) =
      link w • leftSide l := by
    have hh := congrArg (fun Z : PM => (pencil l).adjugate * Z) h.image
    change (pencil l).adjugate * (disc • (pencil w * vec true)) =
      (pencil l).adjugate * (overlap w true • vec true) at hh
    rw [overlap_link,mul_smul_comm,mul_smul_comm] at hh
    unfold w run at hh
    rw [pencil_append,pencil_append,mul_assoc (pencil l),mul_assoc (pencil (List.replicate _ _)),
      ← mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,one_mul,← mul_smul] at hh
    exact hh
  have hh := ha.projective hx hy he
  unfold recoverRun
  omega

end
end Burau4.Compass.OpenSlot

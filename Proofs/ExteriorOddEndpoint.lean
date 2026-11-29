import Proofs.ExteriorOddEndpointFrame
import Mathlib.Data.List.Rotate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! Detection of the alternating adjacent-magnitude odd-run family. -/

namespace Burau4.ExteriorOddEndpoint

open Polynomial LaurentLeadingProducts CubePingPong

noncomputable section

private abbrev Pol := Polynomial ℤ

/-- Intertwining with the frame whose columns represent the new coordinates. -/
def Forward (source target raw : M) (d : ℕ) (c : Pol) (p : P) : Prop :=
  ((X^d*c).toLaurent) • (raw*source) = target*embed p

private theorem scale_product (d e : ℕ) (c h : Pol) :
    (X^(e+d)*(h*c)).toLaurent = (X^e*h).toLaurent * (X^d*c).toLaurent := by
  rw [← map_mul, pow_add]
  congr 1
  ring

theorem Forward.mul {source middle target A B : M} {d e : ℕ} {c h : Pol} {p q : P}
    (outer : Forward middle target B e h q) (inner : Forward source middle A d c p) :
    Forward source target (B*A) (e+d) (h*c) (q*p) := by
  unfold Forward at *
  rw [scale_product, ← smul_smul, mul_assoc, ← Matrix.mul_smul, inner,
    ← mul_assoc B middle, ← Matrix.smul_mul, outer, mul_assoc, map_mul]

theorem Forward.remove_parameter {source target A : M} {d : ℕ} {c : Pol} {p : P}
    (h : Forward source target A (d+1) c ((X : Pol) • p)) :
    Forward source target A d c p := by
  unfold Forward at *
  rw [pow_succ', mul_assoc, map_mul, ← smul_smul, embed_smul, Matrix.mul_smul] at h
  exact smul_right_injective M (Polynomial.toLaurent_ne_zero.mpr Polynomial.X_ne_zero) h

theorem Forward.ne_one {f A : M} {d : ℕ} {c : Pol} {p : P}
    (h : Forward f f A d c p) (hf : f.det ≠ 0) (hd : 0 < d) (hp : constant p ≠ 0) :
    A ≠ 1 := by
  have certificate : Normalizes f.transpose f.transpose A.transpose d c p.transpose := by
    have ht := (congrArg Matrix.transpose h).symm
    simpa only [Forward, Normalizes, Matrix.transpose_smul, Matrix.transpose_mul,
      show embed p.transpose = (embed p).transpose from rfl] using ht
  have hlead : constant p.transpose ≠ 0 := by
    intro hz
    apply hp
    change (constant p).transpose = 0 at hz
    exact Matrix.transpose_injective (hz.trans Matrix.transpose_zero.symm)
  intro ha
  exact certificate.ne_one (by simpa using hf) hd hlead (by simp [ha])

def rawBlock (b : ℕ) (p : ℕ × ℕ) : M := run (b+1) p.2 * run b p.1

def blockOrder (p : ℕ × ℕ) : ℕ :=
  2*(p.1+p.2)+1+(if p.2=0 then 0 else 1)

private theorem block_forward (b : ℕ) (p : ℕ × ℕ) :
    Forward (endpointFrame b) (endpointFrame b) (reverse (rawBlock b p)) (blockOrder p)
      (correction (b+1) * correction b) (block (magnitudeSign b) p.1 p.2) := by
  obtain ⟨k,l⟩ := p
  have hh : Forward (endpointFrame b) (endpointFrame b) (reverse (run (b+1) l))
      (2*l+1) (correction (b+1)) (high (magnitudeSign b) l) := high_interpreted b l
  have hl : Forward (endpointFrame b) (endpointFrame b) (reverse (run b k))
      (2*k+1) (correction b) (low (magnitudeSign b) k) := low_interpreted b k
  have h := hh.mul hl
  rw [rawBlock, map_mul]
  by_cases hzero : l=0
  · subst l
    rw [← delayed_factor (magnitudeSign b) k (sign_square b)] at h
    have horder : 2*0+1+(2*k+1) = blockOrder (k,0)+1 := by simp [blockOrder]; omega
    rw [horder] at h
    exact h.remove_parameter
  · simpa only [blockOrder, block, ite_eq_right hzero, Prod.fst, Prod.snd,
      show 2*l+1+(2*k+1) = 2*(k+l)+1+1 by omega] using h

private theorem product_forward (b : ℕ) (pairs : List (ℕ × ℕ)) :
    Forward (endpointFrame b) (endpointFrame b) (reverse (pairs.map (rawBlock b)).prod)
      (pairs.map blockOrder).sum
      ((List.replicate pairs.length (correction (b+1)*correction b)).prod)
      (pairs.map (fun p => block (magnitudeSign b) p.1 p.2)).prod := by
  induction pairs with
  | nil => simp [Forward]
  | cons p rest ih =>
    simpa only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons,
      List.replicate_succ, map_mul] using (block_forward b p).mul ih

/-- A nonempty product with low/high adjacent positive magnitudes in
action order and arbitrary odd runs of negative units is nonidentity. -/
theorem alternating_raw_ne_one (b : ℕ) (pairs : List (ℕ × ℕ)) (hne : pairs ≠ []) :
    (pairs.map (rawBlock b)).prod ≠ 1 := by
  have hpos : 0 < (pairs.map blockOrder).sum := by
    cases pairs with
    | nil => exact (hne rfl).elim
    | cons p rest =>
      simp only [List.map_cons, List.sum_cons, blockOrder]
      omega
  intro h
  apply (product_forward b pairs).ne_one (endpointFrame_det b) hpos
    (product_leading_nonzero (magnitudeSign b) pairs (sign_square b))
  simp [h]

/-- An interval in written matrix order, followed by the odd negative run. -/
def runTurns (b k : ℕ) : List (ℕ × Bool) :=
  (b+1,false) :: List.replicate (2*k+1) (1,true)

/-- The higher interval is leftmost because matrix action is right to left. -/
def alternatingTurns (b : ℕ) (pairs : List (ℕ × ℕ)) : List (ℕ × Bool) :=
  pairs.flatMap fun p => runTurns (b+1) p.2 ++ runTurns b p.1

theorem runTurns_matrix (b k : ℕ) :
    ((runTurns b k).map signedBlockMatrix).prod = run b k := by
  have h : signedBlockMatrix (1,true) = negativeTurn := by
    simp [signedBlockMatrix, negativeTurn_eq]
  simp [run, runTurns, h]

theorem alternatingTurns_matrix (b : ℕ) (pairs : List (ℕ × ℕ)) :
    ((alternatingTurns b pairs).map signedBlockMatrix).prod =
      (pairs.map (rawBlock b)).prod := by
  induction pairs with
  | nil => simp [alternatingTurns]
  | cons p rest ih =>
    simp only [alternatingTurns, List.flatMap_cons] at ih ⊢
    simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, ih,
      runTurns_matrix, rawBlock]

/-- Transfer the endpoint calculation to a cyclically alternating
folding syllable spelling with the given turn list. -/
theorem alternating_fold_ne_one (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x :: xs) ++ [x]).IsChain (fun a b => a.generator ≠ b.generator))
    (b : ℕ) (pairs : List (ℕ × ℕ)) (hne : pairs ≠ [])
    (hturns : signedSyllableTurns x xs x = alternatingTurns b pairs) :
    rho (foldFree (signedSyllableWord (x :: xs))) ≠ 1 := by
  rw [ne_eq, rho_signedSyllables_eq_one_iff x xs ha, hturns, alternatingTurns_matrix]
  exact alternating_raw_ne_one b pairs hne

/-- Starting at a different point of a detected cyclic turn list preserves detection. -/
theorem fold_ne_one_of_turn_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x :: xs) ++ [x]).IsChain (fun a b => a.generator ≠ b.generator))
    (turns : List (ℕ × Bool))
    (hturns : List.IsRotated (signedSyllableTurns x xs x) turns)
    (hmat : (turns.map signedBlockMatrix).prod ≠ 1) :
    rho (foldFree (signedSyllableWord (x :: xs))) ≠ 1 := by
  intro h
  let l := signedSyllableTurns x xs x
  have hm : (l.map signedBlockMatrix).prod = 1 := (rho_signedSyllables_eq_one_iff x xs ha).mp h
  obtain ⟨n, hr⟩ := hturns
  change l.rotate n = turns at hr
  let j := n % l.length
  have hsplit : ((l.take j).map signedBlockMatrix).prod *
      ((l.drop j).map signedBlockMatrix).prod = 1 := by
    rwa [← List.prod_append, ← List.map_append, List.take_append_drop]
  apply hmat
  rw [← hr, List.rotate_eq_drop_append_take_mod, List.map_append, List.prod_append]
  exact mul_eq_one_comm.mp hsplit

theorem alternating_fold_ne_one_of_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x :: xs) ++ [x]).IsChain (fun a b => a.generator ≠ b.generator))
    (b : ℕ) (pairs : List (ℕ × ℕ)) (hne : pairs ≠ [])
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (alternatingTurns b pairs)) :
    rho (foldFree (signedSyllableWord (x :: xs))) ≠ 1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [alternatingTurns_matrix]
  exact alternating_raw_ne_one b pairs hne

end

end Burau4.ExteriorOddEndpoint

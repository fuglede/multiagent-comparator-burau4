import Proofs.ExteriorOddEndpointVarying
import Proofs.ExteriorOddUnitJets
import Proofs.Heisenberg

/-! The first-order odd-run coordinates as an integral specialization of the
Laurent turn matrices. Scaling the basis and its inverse clears denominators. -/

namespace Burau4.ExteriorOddUnitJets

open CubePingPong ExteriorOddEndpoint

noncomputable section

private abbrev D := DualNumber ℤ
private abbrev J := Matrix (Fin 3) (Fin 3) D

local instance : DecidableEq D := inferInstanceAs (DecidableEq (ℤ × ℤ))

private def dual (a b : ℤ) : D := (a,b)

@[simp] private theorem dual_mul (a b c d : ℤ) :
    dual a b * dual c d = dual (a*c) (a*d+b*c) := rfl

@[simp] private theorem dual_add (a b c d : ℤ) :
    dual a b + dual c d = dual (a+c) (b+d) := rfl

@[simp] private theorem dual_fst (a b : ℤ) : (dual a b).fst = a := rfl
@[simp] private theorem dual_snd (a b : ℤ) : (dual a b).snd = b := rfl

private abbrev evalMatrix : M →+* J := Heisenberg.evalJet.mapMatrix

private theorem eval_t : Heisenberg.evalJet t = dual (-1) 1 := by
  simp [Heisenberg.evalJet, t, LaurentPolynomial.eval₂_T, Heisenberg.parameter]
  rfl

private theorem eval_u :
    Heisenberg.evalJet (LaurentPolynomial.T (-1)) = dual (-1) (-1) := by
  simp [Heisenberg.evalJet, LaurentPolynomial.eval₂_T]
  rfl

/-- The first-order basis in the original turn coordinates, scaled by four. -/
private def frame : J :=
  !![dual (-4) 4, dual (-6) (-9), dual 8 (-4);
     0, dual (-4) 8, dual 4 (-10);
     dual (-4) 16, dual (-10) 11, dual 8 (-12)]

private def inverseFrame : J :=
  !![dual (-2) (-8), dual 8 32, dual (-2) (-2);
     dual 4 6, dual 0 16, dual (-4) (-18);
     dual 4 8, dual 4 26, dual (-4) (-20)]

private theorem inverse_mul_frame : inverseFrame * frame = (16 : D) • (1 : J) := by
  decide

private def jetMatrix (v : Jet) : J :=
  let e := v.orientation
  let x := v.height+3*v.count
  let y := -v.height-2*v.count
  let lₓ := v.upperHeight+3*v.upperCount
  let lᵧ := -v.upperHeight-2*v.upperCount
  let k := v.scalar
  !![dual 1 (-2*k),dual (e*x) (e*lₓ),dual (e*y) (e*lᵧ);
     dual 0 (2*y),dual e (e*(k+y*x)),dual 0 (e*y*y);
     dual 0 (-2*x),dual 0 (-e*x*x),dual e (e*(k-x*y))]

def emptyJet : Jet := ⟨1,0,0,0,0,0⟩
private def weightJet (a : ℤ) : Jet := ⟨1,a,0,0,0,0⟩
private def repeatJet (q : ℤ) : Jet := ⟨1,0,0,2*q,0,-3*q⟩

private theorem empty_matrix : jetMatrix emptyJet = 1 := by decide

private def rawH : J := !![dual 1 1,1,0; 0,1,0; 0,1,dual 1 (-1)]
private def rawJ : J := !![1,0,dual (-2) (-1); 1,0,-1; 1,dual 1 (-1),dual (-2) 1]
private def rawTurn : J := !![-1,1,0; -1,0,1; -1,0,0]

private def rawK : J :=
  !![dual (-2) (-1), dual 1 1, 1; -1,0,1; dual (-2) 1,0,1]

private def rawJ₂ : J :=
  !![dual (-1) (-1), dual (-2) 1, dual 2 (-1);
     0, dual (-1) 1, dual 0 (-2);
     0, dual (-2) 3, dual 1 (-4)]

private def rawJ₃ : J :=
  !![dual (-1) (-1), dual 2 (-3), dual 0 6;
     dual (-1) (-1), dual 0 (-2), dual 1 3;
     dual (-1) (-1), dual 1 (-5), dual 0 6]

private theorem eval_H : evalMatrix firstMatrix = rawH := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [firstMatrix, rawH, eval_t, eval_u] <;> rfl

private theorem eval_J : evalMatrix negativeTurn = rawJ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [negativeTurn, rawJ, eval_t, eval_u] <;> decide

private theorem eval_turn : evalMatrix quarterTurn = rawTurn := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [quarterTurn, rawTurn]

private theorem eval_K : evalMatrix (signedBlockMatrix (1,false)) = rawK := by
  change evalMatrix (firstMatrix^1 * quarterTurn) = rawK
  rw [pow_one, map_mul, eval_H, eval_turn]
  decide

private theorem rawJ_square : rawJ^2 = rawJ₂ := by decide

private theorem rawJ_cube : rawJ^3 = rawJ₃ := by
  change rawJ^(2+1) = rawJ₃
  rw [pow_succ, rawJ_square]
  decide

private def Intertwines (a : M) (j : Jet) : Prop :=
  evalMatrix a * frame = frame * jetMatrix j

private theorem intertwines_H : Intertwines firstMatrix (weightJet 1) := by
  rw [Intertwines, eval_H]
  decide

private theorem intertwines_even_unit :
    Intertwines (signedBlockMatrix (1,false) * negativeTurn) (evenInterval (-1) 0) := by
  rw [Intertwines, map_mul, eval_K, eval_J]
  decide

private theorem intertwines_odd_unit :
    Intertwines (signedBlockMatrix (1,false) * negativeTurn^3) (oddInterval (-1) 0) := by
  rw [Intertwines, map_mul, map_pow, eval_K, eval_J, rawJ_cube]
  decide

private theorem intertwines_repeat : Intertwines (negativeTurn^4) (repeatJet 1) := by
  rw [Intertwines, map_pow, eval_J, show (4:ℕ)=2*2 by decide, pow_mul, rawJ_square]
  decide

private def Signed (v : Jet) : Prop := v.orientation=1 ∨ v.orientation= -1

private theorem signed_compose {u v : Jet} (hu : Signed u) (hv : Signed v) :
    Signed (compose u v) := by
  unfold Signed at *
  change u.orientation*v.orientation=1 ∨ u.orientation*v.orientation= -1
  rcases hu with h | h <;> rcases hv with h' | h' <;> simp [h,h']

private theorem matrix_compose (u v : Jet) (hu : Signed u) (hv : Signed v) :
    jetMatrix (compose u v) = jetMatrix u * jetMatrix v := by
  obtain ⟨e,h,d,k,l,m⟩ := u
  obtain ⟨e',h',d',k',l',m'⟩ := v
  change e=1 ∨ e= -1 at hu
  change e'=1 ∨ e'= -1 at hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    apply Matrix.ext
  all_goals
    intro i j
    fin_cases i <;> fin_cases j <;>
      apply TrivSqZeroExt.ext <;>
      simp [compose, jetMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem Intertwines.mul {a b : M} {u v : Jet}
    (ha : Intertwines a u) (hb : Intertwines b v) (hu : Signed u) (hv : Signed v) :
    Intertwines (a*b) (compose u v) := by
  unfold Intertwines at *
  rw [map_mul, mul_assoc, hb, ← mul_assoc (evalMatrix a), ha,
    mul_assoc, matrix_compose u v hu hv]

private theorem intertwines_one : Intertwines 1 emptyJet := by
  simp [Intertwines, empty_matrix]

private theorem weight_add (a b : ℤ) :
    compose (weightJet a) (weightJet b) = weightJet (a+b) := by
  simp [compose, weightJet]

private theorem repeat_add (p q : ℤ) :
    compose (repeatJet p) (repeatJet q) = repeatJet (p+q) := by
  simp [compose, repeatJet]
  exact ⟨by ring, by ring⟩

private theorem intertwines_weight (b : ℕ) : Intertwines (firstMatrix^b) (weightJet b) := by
  induction b with
  | zero => exact intertwines_one
  | succ b ih =>
    have h := intertwines_H.mul ih (.inl rfl) (.inl rfl)
    rw [weight_add, add_comm (1 : ℤ)] at h
    simpa only [pow_succ', Nat.cast_succ] using h

private theorem intertwines_repeats (q : ℕ) :
    Intertwines ((negativeTurn^4)^q) (repeatJet q) := by
  induction q with
  | zero => exact intertwines_one
  | succ q ih =>
    have h := intertwines_repeat.mul ih (.inl rfl) (.inl rfl)
    rw [repeat_add, add_comm (1 : ℤ)] at h
    simpa only [pow_succ', Nat.cast_succ] using h

private theorem even_shift (b p : ℤ) :
    compose (weightJet b) (compose (evenInterval (-1) 0) (repeatJet p)) =
      evenInterval (b-1) p := by
  simp [compose, weightJet, evenInterval, repeatJet]
  repeat' apply And.intro
  all_goals ring

private theorem odd_shift (b q : ℤ) :
    compose (weightJet b) (compose (oddInterval (-1) 0) (repeatJet q)) =
      oddInterval (b-1) q := by
  simp [compose, weightJet, oddInterval, repeatJet]
  repeat' apply And.intro
  all_goals ring

private theorem positive_split (b : ℕ) :
    signedBlockMatrix (b+1,false) = firstMatrix^b * signedBlockMatrix (1,false) := by
  simp [signedBlockMatrix, pow_succ, mul_assoc]

private theorem intertwines_even (b p : ℕ) :
    Intertwines (run b (2*p)) (evenInterval ((b : ℤ)-1) p) := by
  rw [run, positive_split, show 2*(2*p)+1=1+4*p by omega,
    pow_add, pow_one, pow_mul, mul_assoc, ← mul_assoc (signedBlockMatrix (1,false))]
  have h := intertwines_even_unit.mul (intertwines_repeats p) (.inl rfl) (.inl rfl)
  have h' := (intertwines_weight b).mul h (.inl rfl) (.inl rfl)
  rwa [even_shift] at h'

private theorem intertwines_odd (b q : ℕ) :
    Intertwines (run b (2*q+1)) (oddInterval ((b : ℤ)-1) q) := by
  rw [run, positive_split, show 2*(2*q+1)+1=3+4*q by omega,
    pow_add, pow_mul, mul_assoc, ← mul_assoc (signedBlockMatrix (1,false))]
  have h := intertwines_odd_unit.mul (intertwines_repeats q) (.inr rfl) (.inl rfl)
  have h' := (intertwines_weight b).mul h (.inl rfl) (.inr rfl)
  rwa [odd_shift] at h'

/-- First-order coordinates of an interval with positive magnitude `b+1`
and a negative unit run of length `2*k+1`. -/
def intervalJet (b k : ℕ) : Jet :=
  if k%2=0 then evenInterval ((b : ℤ)-1) (k/2 : ℕ)
  else oddInterval ((b : ℤ)-1) (k/2 : ℕ)

theorem intervalJet_even (b p : ℕ) : intervalJet b (2*p) = evenInterval ((b : ℤ)-1) p := by
  simp [intervalJet, show 2*p%2=0 by omega, show 2*p/2=p by omega]

theorem intervalJet_odd (b q : ℕ) : intervalJet b (2*q+1) = oddInterval ((b : ℤ)-1) q := by
  simp [intervalJet, show (2*q+1)%2=1 by omega, show (2*q+1)/2=q by omega]

private theorem signed_interval (b k : ℕ) : Signed (intervalJet b k) := by
  unfold intervalJet
  split <;> simp [Signed, evenInterval, oddInterval]

private theorem intertwines_interval (b k : ℕ) : Intertwines (run b k) (intervalJet b k) := by
  rcases (show k=2*(k/2) ∨ k=2*(k/2)+1 by omega) with h | h
  · simpa only [← h] using (show Intertwines (run b (2*(k/2))) (intervalJet b (2*(k/2))) by
      rw [intervalJet_even]
      exact intertwines_even b (k/2))
  · simpa only [← h] using (show Intertwines (run b (2*(k/2)+1)) (intervalJet b (2*(k/2)+1)) by
      rw [intervalJet_odd]
      exact intertwines_odd b (k/2))

/-- Fold the first-order coordinates through the intervals in written order. -/
def firstOrder : List (ℕ × ℕ) → Jet
  | [] => emptyJet
  | (b,k)::rest => compose (intervalJet b k) (firstOrder rest)

private theorem intertwines_list (intervals : List (ℕ × ℕ)) :
    Signed (firstOrder intervals) ∧
    Intertwines ((intervals.map (fun p => run p.1 p.2)).prod) (firstOrder intervals) := by
  induction intervals with
  | nil => exact ⟨.inl rfl, intertwines_one⟩
  | cons p rest ih =>
    obtain ⟨b,k⟩ := p
    have h := signed_interval b k
    exact ⟨signed_compose h ih.1, (intertwines_interval b k).mul ih.2 h ih.1⟩

private theorem cancel_frame {a b : J} (h : frame*a = frame*b) : a=b := by
  have h := congrArg (fun m : J => inverseFrame*m) h
  simp only [← mul_assoc, inverse_mul_frame, Matrix.smul_mul, one_mul] at h
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext
  · have hf := congrArg (fun m : J => (m i j).fst) h
    change ((16 : D)*a i j).fst = ((16 : D)*b i j).fst at hf
    change (16 : ℤ)*(a i j).fst = (16 : ℤ)*(b i j).fst at hf
    omega
  · have hs := congrArg (fun m : J => (m i j).snd) h
    change ((16 : D)*a i j).snd = ((16 : D)*b i j).snd at hs
    simp only [DualNumber.snd_mul, show (16 : D).fst=(16 : ℤ) from rfl,
      show (16 : D).snd=0 from rfl, zero_mul, add_zero] at hs
    omega

private theorem jet_eq_empty {v : Jet} (h : jetMatrix v=1) : v=emptyJet := by
  have he : v.orientation=1 := by
    simpa [jetMatrix] using congrArg (fun m : J => (m 1 1).fst) h
  have hx : v.height+3*v.count=0 := by
    simpa [jetMatrix, he] using congrArg (fun m : J => (m 0 1).fst) h
  have hy : -v.height-2*v.count=0 := by
    simpa [jetMatrix, he] using congrArg (fun m : J => (m 0 2).fst) h
  have hl : v.upperHeight+3*v.upperCount=0 := by
    simpa [jetMatrix, he] using congrArg (fun m : J => (m 0 1).snd) h
  have hm : -v.upperHeight-2*v.upperCount=0 := by
    simpa [jetMatrix, he] using congrArg (fun m : J => (m 0 2).snd) h
  have hs : -2*v.scalar=0 := by
    simpa [jetMatrix] using congrArg (fun m : J => (m 0 0).snd) h
  have hh : v.height=0 := by omega
  have hd : v.count=0 := by omega
  have hk : v.scalar=0 := by omega
  have hu : v.upperHeight=0 := by omega
  have hv : v.upperCount=0 := by omega
  cases v
  simp [emptyJet] at he hh hd hk hu hv ⊢
  exact ⟨he, hh, hd, hk, hu, hv⟩

/-- Identity of the Laurent product forces all first-order coordinates
to equal those of the empty product. -/
theorem runs_eq_one_implies_firstOrder (intervals : List (ℕ × ℕ))
    (h : ((intervals.map (fun p => run p.1 p.2)).prod)=1) : firstOrder intervals=emptyJet := by
  have hh := (intertwines_list intervals).2
  unfold Intertwines at hh
  rw [h, map_one, one_mul] at hh
  apply jet_eq_empty
  exact cancel_frame (hh.symm.trans (mul_one _).symm)

theorem fold_ne_one_of_oddRunJet (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x::xs)++[x]).IsChain (fun a b => a.generator≠b.generator))
    (intervals : List (ℕ × ℕ))
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (varyingTurns intervals))
    (hjet : firstOrder intervals≠emptyJet) :
    rho (foldFree (signedSyllableWord (x::xs)))≠1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [varyingTurns_matrix]
  exact fun h => hjet (runs_eq_one_implies_firstOrder intervals h)

end

end Burau4.ExteriorOddUnitJets

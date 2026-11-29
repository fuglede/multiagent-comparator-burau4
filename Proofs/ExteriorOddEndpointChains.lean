import Proofs.ExteriorOddEndpointVarying

/-! Consecutive unit rises with one negative unit after each positive turn. -/

namespace Burau4.ExteriorOddEndpoint

open LaurentLeadingProducts Polynomial CubePingPong
open scoped Matrix

noncomputable section

private abbrev Pol := Polynomial ℤ
private abbrev Vec := Fin 3 → Pol
private abbrev Lead := Fin 3 → ℤ

/-- A transition in coordinates `(U, -s*x, V)` after extracting the
outgoing sign. The argument `a` is the product of the two boundary signs. -/
private def unitTransfer (a : ℤ) (d : ℕ) : P :=
  !![1+X^3,C a*X^d*(1+X),-(X^2*(1+X));
     1-X^4,0,X^3*(1+X);
     0,C a*X^d*(1+X),0]

private def unitRise : P := unitTransfer (-1) 0

private def fall (a : ℤ) (h : ℕ) : P :=
  !![1+X^3,C a*X^(h+1)*(1+X),-(X*(1+X));
     1-X^4,0,X^2*(1+X);
     0,C a*X^(h+1)*(1+X),0]

private def stretch : P := Matrix.diagonal ![X,1,1]

private theorem unitTransfer_stretch (a : ℤ) (h : ℕ) :
    unitTransfer a (h+2) * stretch = (X : Pol) • fall a h := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [stretch, Matrix.mul_diagonal, unitTransfer, fall, pow_succ, smul_eq_mul] <;>
    ring

private structure Jets where
  u : ℤ
  y : ℤ
  v : ℤ
  du : ℤ
  dy : ℤ

private def jets (w : Vec) : Jets :=
  ⟨(w 0).eval 0, (w 1).eval 0, (w 2).eval 0, (w 0).coeff 1, (w 1).coeff 1⟩

private theorem jets_unitRise (w : Vec) :
    jets (unitRise *ᵥ w) =
      ⟨(jets w).u - (jets w).y, (jets w).u, -(jets w).y,
       (jets w).du - (jets w).dy - (jets w).y, (jets w).du⟩ := by
  simp [jets, unitRise, unitTransfer, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    coeff_one_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_X_pow,
    Polynomial.coeff_one]
  ring_nf
  simp

private theorem jets_unitRise_cube (w : Vec) :
    jets ((unitRise ^ 3) *ᵥ w) =
      ⟨-(jets w).u, -(jets w).y, -(jets w).u+(jets w).y,
       -(jets w).du-2*(jets w).u+(jets w).y,
       -(jets w).dy-(jets w).u-(jets w).y⟩ := by
  simp only [pow_succ' unitRise 2, pow_succ' unitRise 1, pow_one,
    ← Matrix.mulVec_mulVec, jets_unitRise]
  congr 1 <;> ring

private theorem jets_unitRise_thirds (q : ℕ) (w : Vec) (hw : (jets w).y = (jets w).u) :
    let j := jets ((unitRise ^ (3*q)) *ᵥ w)
    let e : ℤ := (-1)^q
    j.u = e*(jets w).u ∧ j.y = e*(jets w).u ∧
    j.du = e*((jets w).du+(q : ℤ)*(jets w).u) ∧
    j.dy = e*((jets w).dy+2*(q : ℤ)*(jets w).u) := by
  induction q with
  | zero => simp [hw]
  | succ q ih =>
    obtain ⟨hu, hy, hdu, hdy⟩ := ih
    rw [Nat.mul_succ, add_comm (3*q) 3, pow_add,
      ← Matrix.mulVec_mulVec, jets_unitRise_cube]
    rw [hu, hy, hdu, hdy, pow_succ, Nat.cast_succ]
    exact ⟨by ring, by ring, by ring, by ring⟩

private theorem jets_fall (a : ℤ) (h : ℕ) (w : Lead) :
    jets (fall a h *ᵥ (C ∘ w)) =
      ⟨w 0,w 0,0,(if h=0 then a else 0)*w 1-w 2,0⟩ := by
  cases h <;>
    simp [jets, fall, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      coeff_one_mul,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  ring

private def chainTable (a : ℤ) (h n : ℕ) : P := unitRise ^ n * fall a h

private theorem chain_thirds (a : ℤ) (h q : ℕ) (w : Lead) :
    let j := jets (chainTable a h (3*q) *ᵥ (C ∘ w))
    let e : ℤ := (-1)^q
    j.u = e*w 0 ∧ j.y = e*w 0 ∧
    j.du = e*((if h=0 then a else 0)*w 1-w 2+(q : ℤ)*w 0) ∧
    j.dy = e*(2*(q : ℤ)*w 0) := by
  simpa only [chainTable, ← Matrix.mulVec_mulVec, jets_fall, zero_add] using
    jets_unitRise_thirds q (fall a h *ᵥ (C ∘ w)) (by rw [jets_fall])

private theorem chain_delayed_jet (a : ℤ) (h q : ℕ) (w : Lead) :
    let j := jets (chainTable a h (3*q+1) *ᵥ (C ∘ w))
    let e : ℤ := (-1)^q
    j.u = 0 ∧ j.y = e*w 0 ∧ j.v = -(e*w 0) ∧
    j.du = e*((if h=0 then a else 0)*w 1-w 2-((q : ℤ)+1)*w 0) := by
  obtain ⟨hu, hy, hdu, hdy⟩ := chain_thirds a h q w
  simp only [chainTable, pow_succ' unitRise (3*q), mul_assoc, ← Matrix.mulVec_mulVec,
    jets_unitRise] at hu hy hdu hdy ⊢
  rw [hu, hy, hdu, hdy]
  exact ⟨by ring, rfl, rfl, by ring⟩

private theorem chain_two_jet (a : ℤ) (h q : ℕ) (w : Lead) :
    (jets (chainTable a h (3*q+2) *ᵥ (C ∘ w))).u = -((-1 : ℤ)^q*w 0) := by
  obtain ⟨hu, hy, _, _⟩ := chain_delayed_jet a h q w
  simp only [chainTable, show 3*q+2 = (3*q+1)+1 by omega,
    pow_succ' unitRise (3*q+1), mul_assoc, ← Matrix.mulVec_mulVec, jets_unitRise] at hu hy ⊢
  rw [hu, hy, zero_sub]

private def evaluate (w : Vec) : Lead := fun i => (w i).eval 0

private theorem evaluate_mulVec (p : P) (w : Vec) :
    evaluate (p *ᵥ w) = constant p *ᵥ evaluate w :=
  funext (RingHom.map_mulVec (Polynomial.evalRingHom (0 : ℤ)) p w)

private def normalTable (p : P) : P := fun i j => if i=0 then p i j else X*p i j

private def delayedTable (p : P) : P := fun i j => if i=0 then (p i j).divX else p i j

private theorem stretch_normalTable (p : P) : stretch * normalTable p = (X : Pol) • p := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> simp [stretch, Matrix.diagonal_mul, normalTable, smul_eq_mul]

private theorem stretch_delayedTable (p : P) (hp : ∀ j, (p 0 j).eval 0 = 0) :
    stretch * delayedTable p = p := by
  apply Matrix.ext
  intro i j
  fin_cases i
  · simpa [stretch, Matrix.diagonal_mul, delayedTable, Polynomial.coeff_zero_eq_eval_zero,
      hp j] using X_mul_divX_add (p 0 j)
  all_goals simp [stretch, Matrix.diagonal_mul, delayedTable]

private theorem chain_delayed_row (a : ℤ) (h q : ℕ) (j : Fin 3) :
    (chainTable a h (3*q+1) 0 j).eval 0 = 0 := by
  have hh := (chain_delayed_jet a h q (Pi.single j 1)).1
  change evaluate (chainTable a h (3*q+1) *ᵥ (C ∘ Pi.single j 1)) 0 = 0 at hh
  have he : evaluate (C ∘ Pi.single j 1 : Vec) = Pi.single j 1 := by
    funext i
    simp [evaluate]
  rw [evaluate_mulVec, he, Matrix.mulVec_single_one] at hh
  exact hh

private def delays (n : ℕ) : ℕ := if n%3=1 then 1 else 0

private def chainPolynomial (a : ℤ) (h n : ℕ) : P :=
  if n%3=1 then delayedTable (chainTable a h n) else normalTable (chainTable a h n)

private theorem chain_stretch (a : ℤ) (h n : ℕ) :
    (unitRise^n * unitTransfer a (h+2)) * stretch =
      (X^(delays n) : Pol) • (stretch * chainPolynomial a h n) := by
  rw [mul_assoc, unitTransfer_stretch, Matrix.mul_smul, ← chainTable]
  by_cases hd : n%3=1
  · obtain ⟨q,rfl⟩ : ∃ q, n = 3*q+1 := ⟨n/3, by omega⟩
    rw [delays, chainPolynomial, ite_eq_left hd, ite_eq_left hd, pow_one,
      stretch_delayedTable _ (chain_delayed_row a h q)]
  · rw [delays, chainPolynomial, ite_eq_right hd, ite_eq_right hd, pow_zero, one_smul,
      stretch_normalTable]

private theorem normalTable_lead (p : P) (w : Lead) :
    constant (normalTable p) *ᵥ w = ![(jets (p *ᵥ (C ∘ w))).u,0,0] := by
  ext i
  fin_cases i <;>
    simp [constant, normalTable, jets, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem delayedTable_lead (p : P) (w : Lead) :
    let j := jets (p *ᵥ (C ∘ w))
    constant (delayedTable p) *ᵥ w = ![j.du,j.y,j.v] := by
  ext i
  fin_cases i <;>
    simp [constant, delayedTable, jets, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]

private def inCone (w : Lead) : Prop := w 0 ≠ 0 ∧ w 1 = -w 2 ∧ 0 ≤ w 0*w 2

private theorem chain_preserves (a : ℤ) (h n : ℕ) (ha : h=0 → a = -1)
    (w : Lead) (hw : inCone w) :
    inCone (constant (chainPolynomial a h n) *ᵥ w) := by
  let q := n/3
  by_cases hd : n%3=1
  · have hn : n=3*q+1 := by dsimp [q]; omega
    rw [chainPolynomial, ite_eq_left hd, delayedTable_lead, hn]
    obtain ⟨_, hy, hv, hu⟩ := chain_delayed_jet a h q w
    let j := jets (chainTable a h (3*q+1) *ᵥ (C ∘ w))
    change j.du ≠ 0 ∧ j.y = -j.v ∧ 0 ≤ j.du*j.v
    dsimp only [j]
    simp only [hy, hv, hu, neg_neg, true_and]
    let e : ℤ := (-1)^q
    let c : ℤ := if h=0 then 0 else 1
    have hc : (if h=0 then a else 0)*w 1-w 2 = -(c*w 2) := by
      by_cases hh : h=0
      · simp [c, hh, ha hh, hw.2.1]
      · simp [c, hh]
    have he : e*e=1 := by dsimp [e]; rw [← mul_pow]; norm_num
    have hpos : 0 < ((q : ℤ)+1)*(w 0*w 0) + c*(w 0*w 2) := by
      apply add_pos_of_pos_of_nonneg
      · exact mul_pos (by positivity) (mul_self_pos.mpr hw.1)
      · exact mul_nonneg (by dsimp [c]; split <;> norm_num) hw.2.2
    rw [hc]
    change e * (-(c*w 2)-((q : ℤ)+1)*w 0) ≠ 0 ∧
      0 ≤ (e * (-(c*w 2)-((q : ℤ)+1)*w 0)) * -(e*w 0)
    have hp : 0 < (e * (-(c*w 2)-((q : ℤ)+1)*w 0)) * -(e*w 0) := by
      calc
        _ = (e*e)*(((q : ℤ)+1)*(w 0*w 0) + c*(w 0*w 2)) := by ring
        _ > 0 := by simpa [he] using hpos
    exact ⟨fun hz => by simp [hz] at hp, hp.le⟩
  · rw [chainPolynomial, ite_eq_right hd, normalTable_lead]
    simp [inCone]
    have he : (-1 : ℤ)^q ≠ 0 := pow_ne_zero _ (by decide)
    rcases (show n=3*q ∨ n=3*q+2 by dsimp [q]; omega) with hn | hn
    · rw [hn, (chain_thirds a h q w).1]
      exact mul_ne_zero he hw.1
    · rw [hn, chain_two_jet]
      exact neg_ne_zero.mpr (mul_ne_zero he hw.1)

private def gauge (s : ℤ) : P := !![0,C (-s),0; 1,0,0; 0,0,1]

private def signedFrame (b : ℕ) : M := boundaryFrame b * embed (gauge (magnitudeSign b))

private def scaledFrame (b : ℕ) : M := signedFrame b * embed stretch

private theorem embed_det (p : P) : (embed p).det = p.det.toLaurent :=
  ((Polynomial.toLaurent : Pol →+* R).map_det p).symm

private theorem scaledFrame_det (b : ℕ) : (scaledFrame b).det ≠ 0 := by
  have hs : magnitudeSign b ≠ 0 := by
    intro hz
    have hs := sign_square b
    simp [hz] at hs
  rw [scaledFrame, signedFrame, Matrix.det_mul, Matrix.det_mul, embed_det, embed_det]
  apply mul_ne_zero (mul_ne_zero (boundaryFrame_det b) _) _
  · apply Polynomial.toLaurent_ne_zero.mpr
    simpa [gauge, Matrix.det_fin_three] using hs
  · apply Polynomial.toLaurent_ne_zero.mpr
    simp [stretch, Fin.prod_univ_three]

private theorem gauge_transition (s a : ℤ) (hs : s*s=1) (d : ℕ) :
    varying s 0 d * gauge a =
      C s • (gauge s * unitTransfer (s*a) d) := by
  have hs' : (s-1)*(s+1)=0 := by
    calc
      _ = s*s-1 := by ring
      _ = 0 := by rw [hs, sub_self]
  have hsign : s=1 ∨ s= -1 := by rcases mul_eq_zero.mp hs' with h | h <;> omega
  rcases hsign with rfl | rfl <;>
    apply Matrix.ext
  all_goals
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [varying, xi, eta, row, runPower, gauge, unitTransfer, Matrix.mul_apply,
        Fin.sum_univ_three, smul_eq_mul] <;> ring

private def signedCorrection (b : ℕ) : Pol := C (magnitudeSign b)*correction b

private theorem unit_forward (previous b d : ℕ)
    (hd : (d : ℤ) = 1+(previous : ℤ)-(b : ℤ)) :
    Forward (signedFrame previous) (signedFrame b) (reverse (run b 0)) 1
      (signedCorrection b) (unitTransfer (magnitudeSign b*magnitudeSign previous) d) := by
  have hf := varying_interpreted previous b 0 d (by simpa using hd)
  simp only [Nat.mul_zero, zero_add, pow_one] at hf
  have h := congrArg (fun A : M => A * embed (gauge (magnitudeSign previous))) hf
  rw [Matrix.smul_mul, mul_assoc (reverse (run b 0)),
    mul_assoc (boundaryFrame b), ← map_mul, gauge_transition _ _ (sign_square b) d,
    embed_smul, Matrix.mul_smul, map_mul embed, ← mul_assoc (boundaryFrame b)] at h
  have hscaled := congrArg (fun A : M => (C (magnitudeSign b)).toLaurent • A) h
  rw [smul_smul, smul_smul, ← map_mul, ← map_mul, ← Polynomial.C_mul,
    sign_square, Polynomial.C_1, map_one, one_smul, mul_left_comm] at hscaled
  simpa only [Forward, signedFrame, signedCorrection, pow_one] using hscaled

private theorem adjacent_signs (b : ℕ) : magnitudeSign (b+1)*magnitudeSign b = -1 := by
  rw [sign_succ, neg_mul, sign_square]

/-- A chain of successive rises, with the last interval first in written order. -/
def unitRises (bottom : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (bottom+n+1) :: unitRises bottom n

/-- One strict fall to `bottom`, then `n` unit rises in action order. -/
def unitChain (bottom n : ℕ) : List ℕ := unitRises bottom n ++ [bottom]

def unitRaw (magnitudes : List ℕ) : M := (magnitudes.map fun b => run b 0).prod

private theorem unitRaw_append (a b : List ℕ) :
    unitRaw (a++b) = unitRaw a * unitRaw b := by simp [unitRaw]

private theorem unitRaw_singleton (b : ℕ) : unitRaw [b] = run b 0 := by simp [unitRaw]

private theorem rises_forward (bottom n : ℕ) :
    Forward (signedFrame bottom) (signedFrame (bottom+n))
      (reverse (unitRaw (unitRises bottom n))) n
      ((unitRises bottom n).map signedCorrection).prod (unitRise^n) := by
  induction n with
  | zero => simp [unitRises, unitRaw, Forward]
  | succ n ih =>
    have h := unit_forward (bottom+n) (bottom+n+1) 0 (by push_cast; ring)
    rw [adjacent_signs] at h
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, unitRises, unitRaw, List.map_cons,
      List.prod_cons, map_mul, Nat.add_comm 1 n, pow_succ', unitRise] using h.mul ih

private def chainOrder (n : ℕ) : ℕ := n+1-delays n

private theorem chainOrder_pos (n : ℕ) : 0 < chainOrder n := by
  unfold chainOrder delays
  split <;> omega

private def chainCorrection (b n : ℕ) : Pol :=
  ((unitRises b n).map signedCorrection).prod * signedCorrection b

private theorem grouped_forward (prev b n : ℕ) (hdrop : b<prev) :
    let h := prev-b-1
    let a := magnitudeSign b*magnitudeSign prev
    Forward (scaledFrame prev) (scaledFrame (b+n)) (reverse (unitRaw (unitChain b n)))
      (chainOrder n) (chainCorrection b n) (chainPolynomial a h n) := by
  let h := prev-b-1
  let a := magnitudeSign b*magnitudeSign prev
  change Forward (scaledFrame prev) (scaledFrame (b+n)) (reverse (unitRaw (unitChain b n)))
    (chainOrder n) (chainCorrection b n) (chainPolynomial a h n)
  have hfall := unit_forward prev b (h+2) (by dsimp [h]; omega)
  have hraw : Forward (signedFrame prev) (signedFrame (b+n))
      (reverse (unitRaw (unitChain b n))) (n+1) (chainCorrection b n)
      (unitRise^n * unitTransfer a (h+2)) := by
    rw [unitChain, unitRaw_append, unitRaw_singleton, map_mul]
    exact (rises_forward b n).mul hfall
  unfold Forward at hraw
  have hf := congrArg (fun A : M => A * embed stretch) hraw
  rw [Matrix.smul_mul, mul_assoc (reverse (unitRaw (unitChain b n))),
    mul_assoc (signedFrame (b+n)), ← map_mul, chain_stretch,
    embed_smul, Matrix.mul_smul, map_mul embed, ← mul_assoc (signedFrame (b+n))] at hf
  by_cases hd : n%3=1
  · apply Forward.remove_parameter
    simpa only [Forward, scaledFrame, chainOrder, delays, ite_eq_left hd, pow_one,
      Nat.sub_add_cancel (show 1≤n+1 by omega), embed_smul, Matrix.mul_smul] using hf
  · simpa only [Forward, scaledFrame, chainOrder, delays, ite_eq_right hd, pow_zero,
      Nat.sub_zero, map_one, one_smul] using hf

/-- A profile of positive magnitudes, indexed by magnitude minus one.
The blocks consist of a strict fall and any number of succeeding unit rises. -/
inductive UnitRiseProfile : ℕ → List ℕ → ℕ → Prop where
  | nil (b : ℕ) : UnitRiseProfile b [] b
  | cons {start previous bottom n : ℕ} {rest : List ℕ}
      (tail : UnitRiseProfile start rest previous) (fall : bottom<previous) :
      UnitRiseProfile start (unitChain bottom n ++ rest) (bottom+n)

private theorem UnitRiseProfile.push {start previous b : ℕ} {word : List ℕ}
    (hp : UnitRiseProfile start word previous) (hne : word ≠ [])
    (hs : b<previous ∨ b=previous+1) : UnitRiseProfile start (b::word) b := by
  rcases hs with hdrop | rfl
  · exact .cons (n := 0) hp hdrop
  · cases hp with
    | nil => exact (hne rfl).elim
    | cons tail hdrop => exact .cons (n := _+1) tail hdrop

private theorem UnitRiseProfile.extend {start previous : ℕ} {word : List ℕ}
    (hp : UnitRiseProfile start word previous) (hne : word ≠ []) (rest : List ℕ)
    (hs : (previous::rest).IsChain (fun a b => b<a ∨ b=a+1)) :
    UnitRiseProfile start (rest.reverse ++ word) (rest.getLastD previous) := by
  induction rest generalizing word previous with
  | nil => exact hp
  | cons b rest ih =>
    obtain ⟨hstep, htail⟩ := List.isChain_cons_cons.mp hs
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.getLastD_cons] using ih (hp.push hne hstep) (by simp) htail

/-- Group an action-ordered list of strict falls and unit rises after
choosing a strict fall as its first step. The result is in written order. -/
theorem UnitRiseProfile.of_action_steps (start first : ℕ) (rest : List ℕ)
    (hfall : first<start)
    (hs : (first::rest).IsChain (fun a b => b<a ∨ b=a+1)) :
    UnitRiseProfile start (first::rest).reverse (rest.getLastD first) := by
  have hfirst : UnitRiseProfile start [first] first :=
    .cons (n := 0) (.nil start) hfall
  rw [List.reverse_cons]
  exact hfirst.extend (by simp) rest hs

private theorem grouped_profile {start finish : ℕ} {word : List ℕ}
    (h : UnitRiseProfile start word finish) :
    ∃ (d : ℕ) (c : Pol) (p : P),
      (word ≠ [] → 0<d) ∧
      Forward (scaledFrame start) (scaledFrame finish) (reverse (unitRaw word)) d c p ∧
      ∀ v, inCone v → inCone (constant p *ᵥ v) := by
  induction h with
  | nil =>
    refine ⟨0,1,1,by simp,by simp [Forward, unitRaw],?_⟩
    intro v hv
    simpa using hv
  | @cons previous b n rest ht hdrop ih =>
    obtain ⟨d,c,p,_,hp,hv⟩ := ih
    let h := previous-b-1
    let a := magnitudeSign b*magnitudeSign previous
    refine ⟨chainOrder n + d, chainCorrection b n*c, chainPolynomial a h n*p,
      fun _ => by have := chainOrder_pos n; omega, ?_, ?_⟩
    · rw [unitRaw_append, map_mul]
      exact (grouped_forward previous b n hdrop).mul hp
    · intro v hc
      rw [map_mul, ← Matrix.mulVec_mulVec]
      apply chain_preserves _ _ _ ?_ _ (hv v hc)
      intro hz
      have hb : previous=b+1 := by dsimp only [h] at hz; omega
      change magnitudeSign b*magnitudeSign previous = -1
      rw [hb, mul_comm, adjacent_signs]

/-- Every nonempty closed profile of strict falls and unit rises, with
exactly one negative unit following every positive turn, is detected. -/
theorem unitRise_raw_ne_one (b : ℕ) (word : List ℕ) (hne : word ≠ [])
    (h : UnitRiseProfile b word b) : unitRaw word ≠ 1 := by
  obtain ⟨d,c,p,hd,hf,hcone⟩ := grouped_profile h
  have hseed : inCone (![1,0,0] : Lead) := by norm_num [inCone]
  have hlead : constant p ≠ 0 := by
    intro hz
    have h := hcone _ hseed
    simp [hz, inCone] at h
  intro h
  exact hf.ne_one (scaledFrame_det b) (hd hne) hlead (by simp [h])

/-- The cyclic turn list of these intervals, in written order. -/
def unitRiseTurns (word : List ℕ) : List (ℕ × Bool) :=
  word.flatMap fun b => runTurns b 0

private theorem unitRiseTurns_matrix (word : List ℕ) :
    ((unitRiseTurns word).map signedBlockMatrix).prod = unitRaw word := by
  induction word with
  | nil => rfl
  | cons b rest ih =>
    simpa only [unitRiseTurns, List.flatMap_cons, List.map_append, List.prod_append,
      unitRaw, List.map_cons, List.prod_cons, runTurns_matrix] using
      congrArg (fun m => run b 0 * m) ih

theorem unitRise_fold_ne_one_of_rotation (x : SignedSyllable) (xs : List SignedSyllable)
    (ha : ((x :: xs) ++ [x]).IsChain (fun a b => a.generator ≠ b.generator))
    (b : ℕ) (word : List ℕ) (hne : word ≠ []) (h : UnitRiseProfile b word b)
    (hturns : List.IsRotated (signedSyllableTurns x xs x) (unitRiseTurns word)) :
    rho (foldFree (signedSyllableWord (x :: xs))) ≠ 1 := by
  apply fold_ne_one_of_turn_rotation x xs ha _ hturns
  rw [unitRiseTurns_matrix]
  exact unitRise_raw_ne_one b word hne h

end

end Burau4.ExteriorOddEndpoint

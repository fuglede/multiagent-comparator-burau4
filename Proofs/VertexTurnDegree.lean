import Proofs.LowSpanCycles

/-! Degree growth for alternating plane reflections and diagonal powers. -/

namespace Burau4.VertexTurnDegree

open LaurentPolynomial
open scoped Pointwise

private theorem top_mem {f : R} {n : ℤ} (h : f.degree = n) : n ∈ f.coeff.support :=
  Finset.mem_of_max h

private theorem support_le {f : R} {n j : ℤ} (h : f.degree = n) (hj : j ∈ f.coeff.support) :
    j ≤ n := Finset.le_max_of_eq hj h

private theorem top_of_bounds {f : R} {n : ℤ} (h : n ∈ f.coeff.support)
    (hb : ∀ j ∈ f.coeff.support, j ≤ n) : f.degree = n := by
  exact le_antisymm (Finset.max_le fun j hj => WithBot.coe_le_coe.mpr (hb j hj))
    (Finset.le_max h)

/-- The leading coefficient of a product is the product of the two leading coefficients. -/
theorem coeff_mul_top {f g : R} {n m : ℤ} (hf : f.degree = n) (hg : g.degree = m) :
    (f*g).coeff (n+m) = f.coeff n * g.coeff m := by
  apply AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd
  intro x y hx hy he
  have hx' := support_le hf hx
  have hy' := support_le hg hy
  omega

/-- Laurent upper degrees add for nonzero factors. -/
theorem degree_mul_exact {f g : R} {n m : ℤ} (hf : f.degree = n) (hg : g.degree = m) :
    (f*g).degree = ↑(n+m) := by
  apply top_of_bounds
  · rw [Finsupp.mem_support_iff, coeff_mul_top hf hg]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (top_mem hf))
      (Finsupp.mem_support_iff.mp (top_mem hg))
  · intro j hj
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset f g hj)
    exact add_le_add (support_le hf hx) (support_le hg hy)

private theorem degree_add_of_lt {f g : R} {n m : ℤ} (hf : f.degree = n) (hg : g.degree = m)
    (h : n < m) : (f+g).degree = m ∧ (f+g).coeff m = g.coeff m := by
  have hm : f.coeff m = 0 := Finsupp.notMem_support_iff.mp (Finset.notMem_of_max_lt h hf)
  have hc : (f+g).coeff m = g.coeff m := by simp [AddMonoidAlgebra.coeff_add, hm]
  refine ⟨top_of_bounds (Finsupp.mem_support_iff.mpr (hc ▸ Finsupp.mem_support_iff.mp (top_mem hg))) ?_, hc⟩
  intro j hj
  by_contra hn
  have hnj : m < j := by omega
  have hf0 := Finsupp.notMem_support_iff.mp (Finset.notMem_of_max_lt (h.trans hnj) hf)
  have hg0 := Finsupp.notMem_support_iff.mp (Finset.notMem_of_max_lt hnj hg)
  exact Finsupp.mem_support_iff.mp hj (by simp [AddMonoidAlgebra.coeff_add, hf0, hg0])

/-- Adding terms of unequal Laurent degree retains the higher degree. -/
theorem degree_add_of_ne {f g : R} {n m : ℤ} (hf : f.degree = n) (hg : g.degree = m)
    (hne : n ≠ m) : (f+g).degree = ↑(max n m) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [max_eq_right h.le]
    exact (degree_add_of_lt hf hg h).1
  · rw [max_eq_left h.le, add_comm]
    exact (degree_add_of_lt hg hf h).1

/-- Multiply the first coordinate by a Laurent scalar, then apply a fixed
two-by-two plane matrix. -/
noncomputable def step (E : Matrix (Fin 2) (Fin 2) R) (v : R × R) (l : R) : R × R :=
  (E 0 0 * (l*v.1) + E 0 1 * v.2, E 1 0 * (l*v.1) + E 1 1 * v.2)

private theorem step_degrees {E : Matrix (Fin 2) (Fin 2) R} (hE : ∀ i j, (E i j).degree = 1)
    {v : R × R} {d n : ℤ} {l : R} (h₀ : v.1.degree = d) (h₁ : v.2.degree = d)
    (hl : l.degree = n) (hn : n ≠ 0) :
    (step E v l).1.degree = ↑(d+1+max n 0) ∧ (step E v l).2.degree = ↑(d+1+max n 0) := by
  have hsum (i : Fin 2) : (E i 0 * (l*v.1) + E i 1 * v.2).degree = ↑(d+1+max n 0) := by
    have he₀ := degree_mul_exact (hE i 0) (degree_mul_exact hl h₀)
    have he₁ := degree_mul_exact (hE i 1) h₁
    have e : max (1+(n+d)) (1+d) = d+1+max n 0 := by omega
    rw [degree_add_of_ne he₀ he₁ (by omega), e]
  exact ⟨hsum 0, hsum 1⟩

/-- Across any number of alternating plane steps, both high degrees increase
by one per plane change and by the positive part of each nonzero shift. -/
theorem folded_step_degrees (E : Matrix (Fin 2) (Fin 2) R) (hE : ∀ i j, (E i j).degree = 1)
    (steps : List (ℤ × R)) (hs : ∀ p ∈ steps, p.1 ≠ 0 ∧ p.2.degree = ↑p.1)
    (v : R × R) (d : ℤ) (h₀ : v.1.degree = d) (h₁ : v.2.degree = d) :
    let out := steps.foldl (fun w p => step E w p.2) v
    let degree := d + ((steps.map (fun p => 1 + max p.1 0)).sum : ℤ)
    out.1.degree = ↑degree ∧ out.2.degree = ↑degree := by
  induction steps generalizing v d with
  | nil => simpa using And.intro h₀ h₁
  | cons p tail ih =>
    have hp := hs p (by simp)
    obtain ⟨h₀', h₁'⟩ := step_degrees hE h₀ h₁ hp.2 hp.1
    simpa [add_assoc] using ih (fun q hq => hs q (by simp [hq])) _ _ h₀' h₁'

noncomputable section

local notation "s" => LaurentNorm.s
private abbrev p : R := s-1
private abbrev q : R := 1-t
private abbrev u : R := T (-1)

private def plane : Matrix (Fin 2) (Fin 2) R := !![p,s*invert q;q,-p]
private def oppositePlane : Matrix (Fin 2) (Fin 2) R := !![p,u*s*q;t*invert q,-p]
private def opposite (v : R × R) : R × R := (invert v.1,t*invert v.2)

private theorem invert_s : invert s = s := by simp [LaurentNorm.s, add_comm]

private theorem invert_p : invert p = p := by
  change invert (s-1) = s-1
  simp [invert_s]

private theorem opposite_step (v : R × R) (l : R) :
    opposite (step plane v l) = step oppositePlane (opposite v) (invert l) := by
  have hut : u*t = 1 := by change T (-1) * T 1 = 1; rw [← T_add]; rfl
  apply Prod.ext
  · change invert (p*(l*v.1) + s*invert q*v.2) =
      p*(invert l*invert v.1) + u*s*q*(t*invert v.2)
    simp only [map_add, map_mul, invert_p, invert_s]
    rw [involutive_invert q, show u*s*q*(t*invert v.2) = (u*t)*(s*q*invert v.2) by ring, hut, one_mul]
  · change t*invert (q*(l*v.1) + (-p)*v.2) =
      t*invert q*(invert l*invert v.1) + (-p)*(t*invert v.2)
    simp only [map_add, map_mul, map_neg, invert_p]
    ring

private theorem degree_s : (s).degree = 1 := by
  change (T 1 + T (-1) : R).degree = 1
  rw [degree_add_of_ne (degree_T 1) (degree_T (-1)) (by decide)]
  rfl

private theorem degree_p : p.degree = 1 := by
  have he : p = s + C (-1) := by simp [sub_eq_add_neg]
  rw [he, degree_add_of_ne degree_s (degree_C (show (-1 : ℤ) ≠ 0 by decide)) (by decide)]
  rfl

private theorem degree_q : q.degree = 1 := by
  have he : q = C 1 + C (-1) * T 1 := by simp [t, sub_eq_add_neg]
  rw [he, degree_add_of_ne (degree_C one_ne_zero) (degree_C_mul_T 1 (-1) (by decide)) (by decide)]
  rfl

private theorem degree_invert_q : (invert q).degree = 0 := by
  have he : invert q = C 1 + C (-1) * T (-1) := by simp [t, sub_eq_add_neg]
  rw [he, degree_add_of_ne (degree_C one_ne_zero) (degree_C_mul_T (-1) (-1) (by decide)) (by decide)]
  rfl

private theorem degree_neg_p : (-p).degree = 1 := by
  rw [show -p = C (-1) * p by simp, degree_mul_exact (degree_C (show (-1 : ℤ) ≠ 0 by decide)) degree_p]
  rfl

private theorem plane_degree (i j : Fin 2) : (plane i j).degree = 1 := by
  fin_cases i <;> fin_cases j
  · exact degree_p
  · exact degree_mul_exact degree_s degree_invert_q
  · exact degree_q
  · exact degree_neg_p

private theorem oppositePlane_degree (i j : Fin 2) : (oppositePlane i j).degree = 1 := by
  fin_cases i <;> fin_cases j
  · exact degree_p
  · exact degree_mul_exact (degree_mul_exact (degree_T (-1)) degree_s) degree_q
  · exact degree_mul_exact (degree_T 1) degree_invert_q
  · exact degree_neg_p

private theorem opposite_fold (l : List (ℤ × R)) (v : R × R) :
    opposite (l.foldl (fun w x => step plane w x.2) v) =
      (l.map fun x => (-x.1, invert x.2)).foldl (fun w x => step oppositePlane w x.2) (opposite v) := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih => simp [ih, opposite_step]

private theorem sum_exponents (l : List (ℤ × R)) :
    (l.map fun p => 1 + max p.1 0).sum + (l.map fun p => 1 + max (-p.1) 0).sum =
      2*(l.length : ℤ) + (l.map fun p => |p.1|).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases h : 0 ≤ x.1
    · rw [max_eq_left h, max_eq_right (by omega), abs_of_nonneg h]
      omega
    · rw [max_eq_right (by omega), max_eq_left (by omega), abs_of_neg (by omega)]
      omega

/-- The transverse span after alternating diagonal powers and plane
changes is one plus twice the number of powers plus their absolute sum.
The lower degree is computed as the upper degree of the Laurent conjugate. -/
theorem transverse_span (l : List (ℤ × R))
    (hl : ∀ x ∈ l, x.1 ≠ 0 ∧ x.2.degree = ↑x.1 ∧ (invert x.2).degree = ↑(-x.1)) :
    let qout := (l.foldl (fun w x => step plane w x.2) (p,q)).2
    ∃ hi invHi : ℤ, qout.degree = hi ∧ (invert qout).degree = invHi ∧
      hi + invHi = 2*(l.length : ℤ) + 1 + (l.map fun x => |x.1|).sum := by
  let out := l.foldl (fun w x => step plane w x.2) (p,q)
  let H := (l.map fun p => 1 + max p.1 0).sum
  let L := (l.map fun p => 1 + max (-p.1) 0).sum
  have high := (folded_step_degrees plane plane_degree l
    (fun x hx => ⟨(hl x hx).1, (hl x hx).2.1⟩) (p,q) 1 degree_p degree_q).2
  have hmapped : ∀ x ∈ l.map (fun x : ℤ × R => ((-x.1 : ℤ), invert x.2)), x.1 ≠ 0 ∧ x.2.degree = ↑x.1 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨neg_ne_zero.mpr (hl y hy).1, (hl y hy).2.2⟩
  have low := (folded_step_degrees oppositePlane oppositePlane_degree
    (l.map fun x => (-x.1, invert x.2)) hmapped (opposite (p,q)) 1
    (by change (invert p).degree = 1; rw [invert_p]; exact degree_p)
    (degree_mul_exact (degree_T 1) degree_invert_q)).2
  simp only [List.map_map, Function.comp_def] at low
  rw [← opposite_fold] at low
  change (t * invert out.2).degree = ↑(1+L) at low
  have hi : (invert out.2).degree = ↑L := by
    have e := degree_mul_exact (degree_T (-1)) low
    have h : T (-1) * (t * invert out.2) = invert out.2 := by
      rw [← mul_assoc]
      change (T (-1) * T 1) * _ = _
      rw [← T_add]
      simp
    rw [h] at e
    rwa [show (-1 : ℤ)+(1+L)=L by omega] at e
  refine ⟨1+H, L, high, hi, ?_⟩
  have e := sum_exponents l
  change H+L = _ at e
  omega

/-- A three-edge path pairs its ends by the product of the
two transverse coordinates and the fixed Laurent weight. -/
theorem three_edge_pairing (d₁ q₁ d₂ q₂ : R) :
    (LowSpanCycles.turn d₁ q₁ * LowSpanCycles.turn d₂ q₂) 0 1 = -s * invert q₁ * q₂ := by
  simp [LowSpanCycles.turn, Matrix.mul_apply, Fin.sum_univ_three]

/-- Equal pairings along two three-edge paths give equal Laurent norms
of their two transverse-coordinate products. -/
theorem opposite_three_edge_norm
    (d₁ q₁ d₂ q₂ d₃ q₃ d₄ q₄ : R)
    (h : (LowSpanCycles.turn d₁ q₁ * LowSpanCycles.turn d₂ q₂) 0 1 =
      (LowSpanCycles.turn d₃ q₃ * LowSpanCycles.turn d₄ q₄) 0 1) :
    LaurentNorm.scalar (q₁*q₂) = LaurentNorm.scalar (q₃*q₄) := by
  have hs : s ≠ 0 := by
    intro hz
    have h := degree_s
    rw [hz, degree_zero] at h
    exact WithBot.bot_ne_coe h
  simp only [three_edge_pairing, mul_assoc] at h
  have he := congrArg LaurentNorm.scalar (mul_left_cancel₀ (neg_ne_zero.mpr hs) h)
  simpa [LaurentNorm.scalar, involutive_invert q₁, involutive_invert q₃,
    mul_assoc, mul_comm, mul_left_comm] using he

end

end Burau4.VertexTurnDegree

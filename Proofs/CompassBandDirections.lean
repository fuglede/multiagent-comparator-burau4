import Proofs.CompassBandSingle

/-! Count departures from the strip separately in each direction. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

def pick (d : Bool) : Walk → List ℤ
  | [] => []
  | (i,b)::l => if b = d then i :: pick d l else pick d l

def outside (d : Bool) (v : Walk) := pick d (out v)

theorem high_outside (v : Walk) (d : Bool) : high (outside d v) := by
  induction v with
  | nil => simp [outside,out,pick,high]
  | cons p v ih =>
    obtain ⟨i,b⟩ := p
    unfold outside at *
    rw [out]
    split
    · exact ih
    next hi =>
      rw [pick]
      split
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|h
        · omega
        · exact ih _ h
      · exact ih

theorem outside_part (v : Walk) (d : Bool) (f : ℤ → ℤ) (ha : f 0 = 0) (hb : f 1 = 0) :
    ((outside d v).map f).sum = part d f v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,b⟩ := p
    unfold outside at *
    rw [out,part]
    split
    next h => rcases h with rfl|rfl <;> simp [ha,hb,ih]
    next =>
      rw [pick]
      split <;> simp_all

theorem Matched.equal {v : Walk} (h : Matched v) (d : Bool) :
    sumP (outside (!d) v) = sumP (outside d v) ∧
    sumB (outside (!d) v) = sumB (outside d v) := by
  have hp (b : Bool) : sumP (outside b v) = part b penalty v := outside_part _ _ _ rfl rfl
  have hb (b : Bool) : sumB (outside b v) = part b bias v := outside_part _ _ _ rfl rfl
  simp only [hp,hb]
  cases d
  · exact h
  · exact ⟨h.1.symm,h.2.symm⟩

theorem pick_length (v : Walk) (d : Bool) :
    (pick d v).length + (pick (!d) v).length = v.length := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    obtain ⟨i,b⟩ := p
    cases b <;> cases d <;> simp [pick] at ih ⊢ <;> omega

theorem pick_pair {v : Walk} {d : Bool} {j : ℤ}
    (a : pick d v = [j]) (b : pick (!d) v = [j]) :
    ∃ c, v = [(j,c),(j,!c)] := by
  have hl := pick_length v d
  rw [a,b] at hl
  obtain ⟨⟨x,c⟩,l,rfl,h1⟩ := List.length_eq_succ_iff.mp
    (show v.length = 1+1 from hl.symm)
  obtain ⟨⟨y,e⟩,l,rfl,h2⟩ := List.length_eq_succ_iff.mp h1
  obtain rfl := List.length_eq_zero_iff.mp h2
  refine ⟨c,?_⟩
  cases c <;> cases e <;> cases d <;> simp_all [pick]

theorem few_free {v : Walk} (h : Matched v) (d : Bool)
    (hl : (outside d v).length ≤ 1) (hk : NormalizedReflectionFrame.folded (Y v) = 1) :
    Y v = 1 := by
  obtain ⟨hp,hb⟩ := h.equal d
  have ha := high_outside v d
  have hc := high_outside v (!d)
  cases he : outside d v with
  | nil =>
    rw [he] at hp
    have hg := (nonneg hc).2 hp
    have hu := pick_length (out v) d
    unfold outside at he hg
    rw [he,hg] at hu
    exact inside_free (List.length_eq_zero_iff.mp hu.symm) hk
  | cons j l =>
    rw [he] at hl
    have hz : l = [] := by simp at hl; exact hl
    subst l
    rw [he] at hp hb ha
    have hg := single hc (ha j (by simp))
      (by simpa [sumP] using hp) (by simpa [sumB] using hb)
    obtain ⟨c,hc'⟩ := pick_pair he hg
    exact two_free hc' hk

end
end Burau4.Compass.Signal.Band

import Proofs.CompassVertexBlocks

/-! Track the leading coefficient and its neighbor through a nonzero run. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def cost (i : ℤ) := 1 + max i 0
def loss (i : ℤ) : ℤ := if i=1 ∨ i= -1 then 0 else 1

private theorem join {x y : R} {h p a k i : ℤ}
    (hx : Top x h a k) (hy : Top y p (-a) k) (hd : h-p=i) (hi : i≠0) :
    Top (x+y) (p+max i 0) (if 0 < i then a else -a) (k-1+loss i) := by
  unfold loss
  by_cases hh : 0 < i
  · rw [ite_eq_left hh]
    convert hx.add_lower hy (by omega) (-1) (by ring) using 1 <;> (try split_ifs) <;> omega
  · rw [ite_eq_right hh,add_comm x]
    convert hy.add_lower hx (by omega) (-1) (by ring) using 1 <;> (try split_ifs) <;> omega

theorem row {r b f g : R} {h a t k i : ℤ}
    (hr : Top r 1 t 1) (hb : Top b 1 t 1) (hf : Top f h a k) (hg : Top g h (-a) k)
    (hi : i ≠ 0) :
    Top (r*(T i*f) + b*g) (cost i + h)
      (if 0 < i then t*a else -(t*a)) (loss i+k) := by
  have x := hr.mul ((top_T i).mul hf)
  have y := hb.mul hg
  simp only [one_mul,zero_add,mul_neg] at x y
  unfold cost
  convert join x y (by omega) hi using 1 <;> omega

theorem reflection :
    Top (-P) 1 (-1) 1 ∧ Top (B 0) 1 (-1) 1 ∧ Top (C' 0) 1 1 1 ∧ Top P 1 1 1 := by
  have h := atom_coeffs 0
  simp only [← Matrix.map_apply (f := twist),atom_twisted] at h
  simp only [P,neg_sub,neg_zero,B,C',Sides.S,add_zero,sub_zero,T_zero,one_mul,mul_one] at h ⊢
  exact h



def mass (w : List ℤ) := (w.map cost).sum
def defects (w : List ℤ) := (w.map loss).sum
def front (w : List ℤ) := refl * blocks w

def lead : List ℤ → ℤ
  | [] => -1
  | i::l => if 0 < i then -lead l else lead l

private theorem next (i : ℤ) (w : List ℤ) (j : Fin 3) :
    front (i::w) 1 j = -P * (T i * front w 1 j) + B 0 * front w 2 j ∧
    front (i::w) 2 j = C' 0 * (T i * front w 1 j) + P * front w 2 j := by
  change (refl * (diagonalStep i * front w)) 1 j = _ ∧
    (refl * (diagonalStep i * front w)) 2 j = _
  simp only [Matrix.mul_apply,Fin.sum_univ_three]
  simp [refl,diagonalStep]

theorem column {w : List ℤ} (hz : 0 ∉ w) {j : Fin 3} (hj : j=1 ∨ j=2) :
    Top (front w 1 j) (mass w+1) (lead w) (defects w+1) ∧
    Top (front w 2 j) (mass w+1) (-lead w) (defects w+1) := by
  obtain ⟨r,b,c,e⟩ := reflection
  induction w with
  | nil =>
    rw [front,blocks,mul_one]
    rcases hj with rfl|rfl
    · exact ⟨r,c⟩
    · exact ⟨b,e⟩
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at hz
    obtain ⟨hi,hl⟩ := hz
    obtain ⟨f,g⟩ := ih hl
    have hh := row r b f g (Ne.symm hi)
    have hu := row c e f g (Ne.symm hi)
    rw [(next i l j).1,(next i l j).2]
    simp only [mass,defects,List.map_cons,List.sum_cons,add_assoc,lead,neg_one_mul,
      neg_neg,one_mul,neg_ite] at hh hu ⊢
    exact ⟨hh,hu⟩


/-- The subleading coefficient, relative to the leading one, counts nonunit runs. -/
theorem trace_top {w : List ℤ} (hz : 0 ∉ w) (hn : w ≠ []) :
    ∃ a : ℤ, Top (plane (blocks w)) (mass w) a (defects w) := by
  obtain _|⟨i,l⟩ := w
  · contradiction
  simp only [List.mem_cons,not_or] at hz
  have x := (top_T i).mul (column hz.2 (Or.inl rfl)).1
  have y := (column hz.2 (Or.inr rfl)).2
  simp only [one_mul,zero_add] at x
  have h := join x y (by omega) (Ne.symm hz.1)
  have he : plane (blocks (i::l)) = T i * front l 1 1 + front l 2 2 := by
    rw [plane,blocks,diagonalStep,Matrix.diagonal_mul,Matrix.diagonal_mul]
    change T i * front l 1 1 + 1 * front l 2 2 = _
    rw [one_mul]
  rw [he]
  refine ⟨if 0 < i then lead l else -lead l,?_⟩
  simp only [mass,defects,List.map_cons,List.sum_cons,cost] at h ⊢
  convert h using 1 <;> omega
end
end Burau4.Compass.Signal.Band.Spectrum

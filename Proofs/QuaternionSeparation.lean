import Proofs.QuaternionGraded
import Proofs.LaurentWidth

/-! No nonzero matrix over the ramified Laurent ring is divisible by
arbitrarily high powers of the root. This follows from Laurent width. -/
namespace Burau4.QuaternionCover
open TurnDegrees LaurentNorm LaurentPolynomial NormalizedReflectionFrame
noncomputable section

theorem separated_s {x : R} (h : ∀ k : ℕ, s^k ∣ x) : x = 0 := by
  have hs : Ends s 1 1 := (ends_T 1).add (ends_T (-1)) (by decide) (by decide)
  exact hs.separated (by decide) h

theorem separated_root {x : Ram} (h : ∀ k : ℕ, root^k ∣ x) : x = 0 := by
  have hh (k : ℕ) : s^k ∣ x.re ∧ s^k ∣ x.im := by
    obtain ⟨y,e⟩ := h (2*k)
    rw [pow_mul,pow_two,root_sq,← map_pow] at e
    rw [e]
    exact ⟨⟨y.re,by simp [inc,-map_pow]⟩,⟨y.im,by simp [inc,-map_pow]⟩⟩
  apply QuadraticAlgebra.ext
  · exact separated_s fun k => (hh k).1
  · exact separated_s fun k => (hh k).2

theorem root_dvd {x : Ram} (h : reduce x = 0) : root ∣ x := by
  obtain ⟨g,hg⟩ := div_s (f := x.re) h
  refine ⟨⟨x.im,g⟩,?_⟩
  apply QuadraticAlgebra.ext <;> simp [root,hg]

theorem Term.raise {x : F} {n : ℕ} (h : Term x n 0) : ∃ A, Term x (n+1) A := by
  obtain ⟨X,hx,hX⟩ := h
  have hh (i j : Fin 3) : ∃ z, X i j = root*z :=
    root_dvd (congrArg (fun Z : Mat => Z i j) hX)
  choose Y hy using hh
  let Z : Large := Y
  have he : X = root • Z := Matrix.ext hy
  exact ⟨_,Z,by rw [hx,he,pow_succ,mul_smul],rfl⟩

theorem all_orders (w : F) : (∀ n, w ∈ filtration n) ↔ rho (foldFree w) = 1 := by
  rw [← gauge_eq_one_iff]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply Matrix.ext
    intro i j
    apply separated_root
    intro k
    obtain ⟨A,hA⟩ := h k
    obtain ⟨X,hx,_⟩ := hA.lower
    rw [hx,add_sub_cancel_left]
    exact ⟨X i j,rfl⟩
  · intro h n
    exact ⟨0,0,by simp [h],by apply Matrix.ext; intro i j; simp⟩

theorem leading_term (x : cover) (h : rho (foldFree x) ≠ 1) :
    ∃ n A, 0 < n ∧ Term x n A ∧ A ≠ 0 := by
  by_contra hn
  apply h
  apply (all_orders _).mp
  intro n
  induction n with
  | zero => exact ⟨_,first_term x⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih
    have hz : A = 0 := by_contra fun ha => hn ⟨_,A,Nat.succ_pos _,hA,ha⟩
    rw [hz] at hA
    exact hA.raise

end
end Burau4.QuaternionCover

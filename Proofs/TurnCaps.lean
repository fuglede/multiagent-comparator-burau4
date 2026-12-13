import Proofs.CubeRoot
import Proofs.TurnSpan

/-! Upper bounds and signed endpoint coefficients used in the
two-plane comparison. -/
namespace Burau4.TurnCollection.Sides
open LaurentPolynomial TurnDegrees
noncomputable section

def Cap (f : R) (n : ℤ) := ∀ j, n < j → f.coeff j = 0

structure Head (f : R) (n a : ℤ) : Prop where
  cap : Cap f n
  first : f.coeff n = a

variable {f g : R} {n m a b : ℤ}

theorem Cap.weaken (h : Cap f n) (hn : n ≤ m) : Cap f m :=
  fun i hi => h i (by omega)
theorem Cap.add (h : Cap f n) (k : Cap g m) : Cap (f+g) (max n m) := by
  intro i hi
  simp [h i (by omega),k i (by omega)]
theorem Cap.sub (h : Cap f n) (k : Cap g m) : Cap (f-g) (max n m) := by
  intro i hi
  simp [h i (by omega),k i (by omega)]
theorem Cap.mul (h : Cap f n) (k : Cap g m) : Cap (f*g) (n+m) := by
  intro i hi
  rw [coeff_mul_top h k _ (by omega),k _ (by omega),k _ (by omega),mul_zero,mul_zero,add_zero]

theorem Head.mul (h : Head f n a) (k : Head g m b) : Head (f*g) (n+m) (a*b) := by
  refine ⟨h.cap.mul k.cap,?_⟩
  rw [coeff_mul_top h.cap k.cap _ (by omega),show n+m-n=m by omega,
    k.cap (n+m-(n-1)) (by omega),h.first,k.first,mul_zero,add_zero]

theorem Head.add (h : Head f n a) (k : Cap g m) (hm : m < n) :
    Head (f+g) n a := ⟨(h.cap.add k).weaken (by omega),by simp [h.first,k _ hm]⟩

theorem Head.sub (h : Head f n a) (k : Cap g m) (hm : m < n) :
    Head (f-g) n a := ⟨(h.cap.sub k).weaken (by omega),by simp [h.first,k _ hm]⟩

theorem Head.neg (h : Head f n a) : Head (-f) n (-a) :=
  ⟨fun i hi => by simp [h.cap i hi],by simp [h.first]⟩

theorem Head.lt (h : Head f n a) (ha : a ≠ 0) (k : Cap f m) : n ≤ m := by
  by_contra! e
  exact ha (h.first.symm.trans (k _ e))

theorem head_T (n : ℤ) : Head (T n) n 1 := ⟨(top_T n).above,(top_T n).first⟩
theorem head_one : Head 1 0 1 := by simpa using head_T 0

theorem Span.hi (h : Span f n m) : Head f m (f.coeff m) := by
  refine ⟨fun i hi => ?_,rfl⟩
  by_contra e
  exact hi.not_ge (h.inside i e).2

theorem Span.lo (h : Span f n m) : Head (invert f) (-n) (f.coeff n) := by
  refine ⟨fun i hi => ?_,by simp [invert_apply]⟩
  rw [invert_apply]
  by_contra e
  have := h.inside _ e
  omega

def J : R := 1-P*P
def X (v : ℤ) : R := P * (P + J * T (-v))
def Y (f : R) : R := P * J * f
def N (f : R) : R := 1 - Y f * invert (Y f)

@[simp] theorem bar_S : invert S = S := by simp [S,add_comm]
@[simp] theorem bar_P : invert P = P := by simp [P]
@[simp] theorem bar_J : invert J = J := by simp [J]
@[simp] theorem bar_X (v : ℤ) : invert (X v) = X (-v) := by simp [X]

theorem head_P : Head P 1 1 := by
  rw [P,S,show (1 : R) - (-T 1 + -T (-1)) = T 1 + (1 + T (-1)) by ring]
  exact (head_T _).add (head_one.cap.add (head_T _).cap) (by decide)

theorem head_J : Head J 2 (-1) := by
  rw [J,sub_eq_neg_add]
  exact (head_P.mul head_P).neg.add head_one.cap (by decide)

theorem cap_X (v : ℤ) : Cap (X v) (3+max 0 (-v)) :=
  (head_P.cap.mul (head_P.cap.add (head_J.cap.mul (head_T (-v)).cap))).weaken (by omega)

theorem head_X : Head (X (-1)) 4 (-1) := by
  rw [X,neg_neg,add_comm P]
  exact head_P.mul ((head_J.mul (head_T 1)).add head_P.cap (by decide))

theorem head_N (h : Span f n m) :
    Head (N f) (6+(m-n)) (-(f.coeff m * f.coeff n)) := by
  have hm := h.inside n h.low
  rw [N,Y,map_mul,map_mul,bar_P,bar_J,sub_eq_neg_add]
  have hi := head_P.mul head_J
  convert ((hi.mul h.hi).mul (hi.mul h.lo)).neg.add head_one.cap (by omega) using 1 <;> ring

end
end Burau4.TurnCollection.Sides

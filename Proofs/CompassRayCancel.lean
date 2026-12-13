import Proofs.CompassRayFull

/-! Combine adjacent powers on the same axis. Drop a power when
the two exponents agree, keeping track of nonzero scalar factors. -/
namespace Burau4.Compass.Ray
open Polynomial
noncomputable section

def merge (x y : Atom) : Atom := ⟨y.a,x.n+y.n,x.m+y.m⟩

def keep (x : Atom) (l : List Atom) := if x.n = x.m then l else x::l

def push (x : Atom) : List Atom → List Atom
  | [] => keep x []
  | y::l => if x.a = y.a then keep (merge x y) l else keep x (y::l)

def cancel (l : List Atom) := l.foldr push []

theorem keep_reduced (x : Atom) (l : List Atom) (h : Reduced l)
    (hc : (x::l).IsChain fun a b => a.a ≠ b.a) : Reduced (keep x l) := by
  unfold keep
  split
  · exact h
  · rename_i he
    exact ⟨by simpa using And.intro he h.1,hc⟩

theorem push_reduced (x : Atom) (l : List Atom) (h : Reduced l) : Reduced (push x l) := by
  cases l with
  | nil => exact keep_reduced _ _ h (by simp)
  | cons y l =>
    rw [push]
    split
    · refine keep_reduced _ _ ⟨fun z hz => h.1 z (List.mem_cons_of_mem _ hz),h.2.tail⟩ ?_
      rw [List.isChain_cons]
      exact List.isChain_cons.mp h.2
    · rename_i he
      exact keep_reduced _ _ h (List.isChain_cons_cons.mpr ⟨he,h.2⟩)

theorem cancel_reduced (l : List Atom) : Reduced (cancel l) := by
  induction l with
  | nil => exact ⟨by simp [cancel],by simp [cancel]⟩
  | cons x l ih => exact push_reduced _ _ ih

theorem merge_factor (x y : Atom) (h : x.a = y.a) :
    factor x * factor y = (3 : ℤ[X]) • factor (merge x y) := by
  have ha (a : Axis) : line a * rest a = 0 := by
    rw [rest,mul_sub,mul_smul_comm,mul_one,line_sq,sub_self]
  have hb (a : Axis) : rest a * line a = 0 := by
    rw [rest,sub_mul,smul_mul_assoc,one_mul,line_sq,sub_self]
  have hc (a : Axis) : rest a * rest a = (3 : ℤ[X]) • rest a := by
    nth_rw 1 [rest]
    rw [sub_mul,smul_mul_assoc,one_mul,ha,sub_zero]
  simp only [factor,merge,h,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,line_sq,
    ha,hb,hc,smul_zero,zero_add,add_zero,smul_add,pow_add]
  simp only [← mul_smul,mul_comm,mul_assoc]

def Scaled (A B : PM) := ∃ r : ℤ[X], r ≠ 0 ∧ A = r • B

theorem keep_scaled (x : Atom) (l : List Atom) :
    Scaled (factor x * prod l) (prod (keep x l)) := by
  unfold keep
  split
  · rename_i he
    refine ⟨X^x.m * 3,mul_ne_zero (pow_ne_zero _ X_ne_zero) (by norm_num),?_⟩
    rw [factor,he,← smul_add,rest,add_sub_cancel,smul_mul_assoc,smul_mul_assoc,one_mul,mul_smul]
  · exact ⟨1,one_ne_zero,(one_smul _ _).symm⟩


theorem push_scaled (x : Atom) (l : List Atom) :
    Scaled (factor x * prod l) (prod (push x l)) := by
  cases l with
  | nil => exact keep_scaled x []
  | cons y l =>
    rw [push]
    split
    · rename_i he
      obtain ⟨r,hr,h⟩ := keep_scaled (merge x y) l
      refine ⟨3*r,mul_ne_zero (by norm_num) hr,?_⟩
      rw [prod_cons,← mul_assoc,merge_factor x y he,smul_mul_assoc,h,mul_smul]
    · exact keep_scaled _ _

theorem cancel_scaled (l : List Atom) : Scaled (prod l) (prod (cancel l)) := by
  induction l with
  | nil => exact ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  | cons x l ih =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨s,hs,g⟩ := push_scaled x (cancel l)
    refine ⟨r*s,mul_ne_zero hr hs,?_⟩
    rw [prod_cons,h,mul_smul_comm,g,mul_smul]
    rfl

theorem full_of_cancel {l : List Atom} (h : cancel l ≠ []) : Full (prod l) := by
  obtain ⟨r,hr,he⟩ := cancel_scaled l
  intro i j
  rw [he,Matrix.smul_apply,smul_eq_mul]
  exact mul_ne_zero hr ((cancel_reduced _).full h i j)

end
end Burau4.Compass.Ray

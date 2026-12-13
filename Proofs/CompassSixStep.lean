import Proofs.CompassSeven

/-! Inserting a multiple of six P steps preserves the full integer
state. It changes the polynomial product by rescaling a fixed plane. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def extra (i : ℕ) := List.replicate (6*i) true

theorem scan_six (r : List Bool) :
    scanMoment (true::true::true::true::true::true::r) = scanMoment r := by
  let f : ℤ × ℤ × ℤ × ℤ → ℤ × ℤ × ℤ × ℤ := fun s => (2-s.2.2.1,-s.1,-s.2.1,s.2.2.2)
  have he (l : List Bool) : scanMoment (true::l) = f (scanMoment l) := by
    rw [scanMoment]
    obtain ⟨a,b,c,m⟩ := scanMoment l
    rfl
  simp only [he]
  generalize scanMoment r = v
  obtain ⟨a,b,c,m⟩ := v
  simp [f]

theorem scan_extra (r : List Bool) (i : ℕ) : scanMoment (extra i ++ r) = scanMoment r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [extra,Nat.mul_succ,add_comm,← List.replicate_append_replicate,List.append_assoc]
    exact (scan_six _).trans ih

theorem scan_insert (l r : List Bool) (i : ℕ) :
    scanMoment (l ++ (extra i ++ r)) = scanMoment (l ++ r) := by
  induction l with
  | nil => exact scan_extra r i
  | cons d l ih => simp only [List.cons_append,scanMoment,ih]

theorem moment_insert (l r : List Bool) (i : ℕ) :
    moment (l ++ (extra i ++ r)) = moment (l ++ r) := by
  simpa only [scanMoment_spec] using congrArg (fun s => s.2.2.2) (scan_insert l r i)

/-- The two fixed words can include arbitrary residual P steps. -/
def splitWord (l r : List Bool) (i j : ℕ) := extra i ++ (l ++ (extra j ++ r))

theorem split_high (l r : List Bool) (i j : ℕ) :
    high (splitWord l r i j) = high (l++r) + 4*(i+j) := by
  simp [splitWord,extra,high]
  omega

theorem split_closed (l r : List Bool) (i j : ℕ) :
    Closed (splitWord l r i j) ↔ Closed (l++r) := by
  simp [splitWord,extra,Closed]
  omega

theorem split_odd (l r : List Bool) (i j : ℕ) :
    (splitWord l r i j).length % 2 = 1 ↔ (l++r).length % 2 = 1 := by
  simp [splitWord,extra]
  omega

theorem Square.split_total {l r : List Bool} {i j : ℕ} (h : Square (splitWord l r i j)) :
    moment (l++r) = (high (l++r) : ℤ) + 4*(i+j : ℕ) + 1 := by
  have he := Square.moment_eq (r := splitWord l r i j) (n := 0) h
  rw [List.replicate_zero,List.nil_append,split_high] at he
  unfold splitWord at he
  rw [show moment (extra i ++ (l ++ (extra j ++ r))) = moment (l ++ (extra j ++ r))
      from moment_insert [] _ _,moment_insert] at he
  exact_mod_cast he

theorem same_total {l r : List Bool} {i j a b : ℕ} (h : Square (splitWord l r i j))
    (g : Square (splitWord l r a b)) : i+j = a+b := by
  have := h.split_total
  have := g.split_total
  omega

def planePart : PM := disc • (1 : PM) - projector

def scale6 (i : ℕ) : ℤ[X] := X^(6*i)

theorem p_cube : step X true ^ 3 = scalar 3 - (1+X : ℤ[X]) • projector := by
  rw [pow_succ,pow_two]
  simp [scalar,step,Matrix.one_fin_three,projector]
  (repeat' apply And.intro) <;> ring


theorem scale6_add (i j : ℕ) : scale6 (i+j) = scale6 i * scale6 j := by
  rw [scale6,scale6,scale6,mul_add,pow_add]

theorem scale6_ne (i : ℕ) : scale6 i ≠ 0 := pow_ne_zero _ X_ne_zero

theorem scale6_inj : Function.Injective scale6 := by
  intro i j h
  have he := congrArg natDegree h
  simp [scale6] at he
  omega

theorem p_cube_plane :
    step X true ^ 3 * planePart = (X^3 : ℤ[X]) • planePart := by
  have he : projector * planePart = 0 := by
    rw [planePart,mul_sub,mul_smul_comm,mul_one,proj_square,sub_self]
  rw [p_cube,sub_mul,scalar,smul_mul_assoc,one_mul,smul_mul_assoc,he,smul_zero,sub_zero]

theorem split_power (i : ℕ) :
    disc • pencil (extra i) = projector + scale6 i • planePart := by
  have hu : step X true ^ 6 * projector = projector := by
    have e : step X true ^ 2 * projector = projector := by
      rw [pow_two,mul_assoc,proj_right,mul_neg,proj_right,neg_neg]
    rw [show (6 : ℕ) = 2+2+2 from rfl,pow_add,pow_add,mul_assoc,e,mul_assoc,e,e]
  have hv : step X true ^ 6 * planePart = (X^6 : ℤ[X]) • planePart := by
    rw [show (6 : ℕ) = 3+3 from rfl,pow_add,mul_assoc,p_cube_plane,mul_smul_comm,p_cube_plane,
      ← mul_smul,← pow_add]
  simp only [pencil,extra,List.map_replicate,List.prod_replicate]
  induction i with
  | zero => simp [scale6,planePart]
  | succ i ih =>
    rw [Nat.mul_succ,add_comm,pow_add,← mul_smul_comm,ih,mul_add,hu,mul_smul_comm,hv,
      ← mul_smul,scale6_add]
    rfl

end
end Burau4.Compass

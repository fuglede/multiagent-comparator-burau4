import Proofs.CompassBandLift

/-! Read the first three moments separately on increasing and decreasing steps. -/
namespace Burau4.Compass.Signal.Band
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

def part (d : Bool) (f : ℤ → ℤ) : Walk → ℤ
  | [] => 0
  | (i,b)::v => (if b = d then f i else 0) + part d f v

def signed (f : ℤ → ℤ) (v : Walk) := part true f v - part false f v

theorem signed_pos (i : ℤ) (f : ℤ → ℤ) (v : Walk) :
    signed f ((i,true)::v) = signed f v + f i := by simp [signed,part]; omega

theorem signed_neg (i : ℤ) (f : ℤ → ℤ) (v : Walk) :
    signed f ((i,false)::v) = signed f v - f i := by simp [signed,part]; omega

theorem first_label (w : Walk) :
    signed id (label w) = (count w).a + 2*(count w).b := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · rw [label,signed_neg,ih,count]; simp only [down,id_eq]; omega
    · rw [label,signed_pos,ih,count]; simp only [up,id_eq]; omega

theorem second_label (w : Walk) : signed (· ^ 2) (label w) = energy w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · rw [label,signed_neg,ih,energy]
    · rw [label,signed_pos,ih,energy]

theorem third_label (w : Walk) : signed (· ^ 3) (label w) = cubes w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · rw [label,signed_neg,ih,cubes]
    · rw [label,signed_pos,ih,cubes]

def penalty (j : ℤ) := j*(j-1)
def bias (j : ℤ) := (2*j-1)*penalty j
def gap (j : ℤ) := (distance j : ℤ)

theorem read_penalty (v : Walk) :
    signed penalty v = signed (· ^ 2) v - signed id v ∧
    signed bias v = 2*signed (· ^ 3) v - 3*signed (· ^ 2) v + signed id v := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons p v ih =>
    obtain ⟨i,_|_⟩ := p <;>
      simp only [signed_pos,signed_neg,ih.1,ih.2,id_eq,bias,penalty] <;> constructor <;> ring

def Matched (v : Walk) : Prop :=
  part true penalty v = part false penalty v ∧ part true bias v = part false bias v

theorem matched_label {w : Walk} (h : run w = 1) : Matched (label w) := by
  obtain ⟨a,b⟩ := read_penalty (label w)
  rw [first_label,second_label,zero_energy h,(closed h).2] at a
  rw [first_label,second_label,third_label,zero_energy h,zero_cubes h,(closed h).2] at b
  exact ⟨sub_eq_zero.mp a,sub_eq_zero.mp b⟩

theorem matched_slide {w : Walk} (hn : w ≠ []) (hr : FreeGroup.IsReduced w)
    (h : run w = 1) (m r : ℤ) : Matched (slide m r (label w)) := by
  obtain ⟨_,he,hv⟩ := slide_lift hn hr h m r
  exact he ▸ matched_label hv

end
end Burau4.Compass.Signal.Band

import Proofs.CompassTiles

/-! The two-dimensional integral product is an obstruction to
scalarity, since all divisions together cost strictly less than
the required exponent in a closed word. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

def encodeTiles (b : List Tile) := b.flatMap bits
def drops (b : List Tile) := (b.map loss).sum
def result (b : List Tile) := (b.map small).prod

theorem realizes_tiles (b : List Tile) : Realizes (encodeTiles b) (drops b) (result b) := by
  induction b with
  | nil => exact ⟨1,by simp [encodeTiles,drops,pencil],by simp [result]⟩
  | cons t b ih => exact (tile t).join ih

theorem drops_bound (b : List Tile) : 4 * drops b ≤ (encodeTiles b).length := by
  induction b with
  | nil => exact le_rfl
  | cons t b ih =>
    rw [show drops (t::b) = loss t + drops b from rfl,
      show encodeTiles (t::b) = bits t ++ encodeTiles b from rfl,List.length_append]
    cases t <;> simp [bits,loss,block] <;> omega

theorem drops_lt {l : List Bool} (hc : Closed l) (hn : 0 < l.length)
    {k : ℕ} (hk : 4*k ≤ l.length) : k < high l := by
  unfold Closed at hc
  unfold high
  omega

private theorem base_cancel {A B : PM} (h : base * A = base * B) : A = B := by
  apply Matrix.ext
  intro i j
  have he := congrArg (fun Z : PM => Z i j) h
  simp only [base,Matrix.diagonal_mul] at he
  fin_cases i
  · simpa using he
  · exact mul_left_cancel₀ (X_ne_zero (R := ℤ)) he
  · exact mul_left_cancel₀ (X_ne_zero (R := ℤ)) he

private theorem rail_faithful {A : Plane} (h : rail * A = 0) : A = 0 := by
  have he : (!![1,0,0;0,0,1] : Matrix (Fin 2) (Fin 3) ℤ) * rail = 1 := by decide
  rw [← one_mul A,← he,Matrix.mul_assoc,h,Matrix.mul_zero]

theorem Realizes.zero {l : List Bool} {k a : ℕ} {A : Plane}
    (h : Realizes l k A) (ha : k < a) (he : pencil l = scalar a) : A = 0 := by
  obtain ⟨B,hB,hA⟩ := h
  have hh : B = scalar (a-k) := by
    apply base_cancel
    apply smul_right_injective PM (pow_ne_zero k (X_ne_zero (R := ℤ)))
    dsimp only
    rw [← hB,he,scalar,scalar,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,
      ← mul_smul,← pow_add,Nat.add_sub_of_le ha.le]
  apply rail_faithful
  rw [← hA,hh,scalar,const_smul,zero_pow (show a-k ≠ 0 by omega),zero_smul,Matrix.zero_mul]

theorem Realizes.square_zero {l : List Bool} {k a : ℕ} {A : Plane}
    (h : Realizes l k A) (ha : k < a) (he : pencil l ^ 2 = scalar (a*2)) : A^2 = 0 := by
  rw [pow_two]
  exact (h.join h).zero (a := a*2) (by omega) (by rw [pencil_append,← pow_two,he])

theorem tiles_zero (b : List Tile) (hc : Closed (encodeTiles b))
    (hn : 0 < (encodeTiles b).length)
    (he : pencil (encodeTiles b) ^ 2 = scalar (high (encodeTiles b)*2)) :
    result b ^ 2 = 0 :=
  (realizes_tiles b).square_zero (drops_lt hc hn (drops_bound b)) he

end
end Burau4.Compass

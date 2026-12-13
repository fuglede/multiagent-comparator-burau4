import Proofs.CompassUniformGap

/-! Record the signed prefix at each Q. On these six directions
the correction to the moment counts forward jumps of one or two. -/
namespace Burau4.Compass.Hex
open scoped Fin.CommRing
noncomputable section

abbrev Path := List (Fin 6)

def path : List Bool → Path
  | [] => []
  | true::w => (path w).map (· + 1)
  | false::w => 0 :: (path w).map (· + 5)

def h (s : Path) (i : Fin 6) : ℤ := s.count i

def ahead (i : Fin 6) (s : Path) : ℤ := h s (i+1) + h s (i+2)

def bad : Path → ℤ
  | [] => 0
  | i::s => bad s + ahead i s

theorem h_shift (s : Path) (i j : Fin 6) :
    h (s.map (· + j)) (i+j) = h s i := by
  unfold h
  rw [List.count_map_of_injective _ _ (fun _ _ he => add_right_cancel he)]

theorem h_hist (w : List Bool) (i : Fin 6) : h (path w) i = hist w i := by
  induction w generalizing i with
  | nil => simp [h,path,hist]
  | cons d w ih =>
    cases d
    · have he := h_shift (path w) (i+1) 5
      rw [show i+1+5=i by rw [add_assoc,show (1:Fin 6)+5=0 from rfl,add_zero]] at he
      rw [path,hist,Nat.cast_add,← ih,← he]
      simp [h,List.count_cons,eq_comm (a := (0 : Fin 6))]
    · have he := h_shift (path w) (i-1) 1
      rw [sub_add_cancel] at he
      rw [path,hist,he,ih]

theorem bad_shift (s : Path) (j : Fin 6) : bad (s.map (· + j)) = bad s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.map_cons,bad,bad,ih,ahead,ahead,add_right_comm i j 1,add_right_comm i j 2,
      h_shift,h_shift]

theorem bad_path (w : List Bool) : bad (path w) = badPairs w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    cases d
    · rw [path,bad,bad_shift,ih,ahead,show (0:Fin 6)+1=2+5 by decide,
        show (0:Fin 6)+2=3+5 by decide,h_shift,h_shift,h_hist,h_hist,badPairs]
      omega
    · rw [path,bad_shift,ih,badPairs]

theorem h_cons (i j : Fin 6) (s : Path) : h (i::s) j = h s j + if i=j then 1 else 0 := by
  simp [h,List.count_cons]

theorem h_append (s t : Path) (i : Fin 6) : h (s++t) i = h s i + h t i := by simp [h]

theorem bad_insert (l r : Path) (i : Fin 6) :
    bad (l++i::r) = bad (l++r) + ahead i r + ahead (i+3) l := by
  induction l with
  | nil => simp [bad,ahead,h]
  | cons j l ih =>
    have he (i j : Fin 6) : i = j+1 ↔ j = i+3+2 := by revert i j; decide
    have hf (i j : Fin 6) : i = j+2 ↔ j = i+3+1 := by revert i j; decide
    simp only [List.cons_append,bad,ih,ahead,h_append,h_cons,he i j,hf i j]
    ring

end
end Burau4.Compass.Hex

import Proofs.TurnTies

/-! At minus one all conjugating exponents disappear. A projective
line detects the remaining action as an integer isometry. -/
namespace Burau4.TurnCollection
open TurnDegrees NormalizedReflectionFrame LaurentPolynomial Matrix

def height : List (List ℤ) → ℤ → ℤ
  | [], n => n
  | w::l, n => if w.length % 2 = 0 then -height l n else height l n - 1

noncomputable section
private def ev : R →+* ℤ := eval₂ (RingHom.id ℤ) (-1 : ℤˣ)
private abbrev V := Fin 3 → ℤ
private def line (n : ℤ) : V := ![1+2*n,-1+2*n,-2*n]
private def act (X : Mˣ) (v : V) := X.val.map ev *ᵥ v
private def Sends (X : Mˣ) (m n : ℤ) : Prop :=
  act X (line m) = line n ∨ act X (line m) = -line n

private theorem Sends.mul {X Y : Mˣ} {i j k : ℤ}
    (a : Sends X j k) (b : Sends Y i j) : Sends (X*Y) i k := by
  have he : act (X*Y) (line i) = act X (act Y (line i)) := by
    simp [act,Matrix.map_mul,mulVec_mulVec]
  unfold Sends
  rw [he]
  rcases b with hb|hb
  · rw [hb]; exact a
  · rw [hb,show act X (-line j) = -act X (line j) by simp [act,mulVec_neg]]
    rcases a with ha|ha
    · exact Or.inr (congrArg Neg.neg ha)
    · exact Or.inl (by rw [ha,neg_neg])

private theorem swap_line (i : ℤ) : Sends swap i (-i) := by
  right
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  funext k
  fin_cases k <;> simp [act,line,hs,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

private theorem atom_line (k i : ℤ) : Sends (atom k) i (-1-i) := by
  let f := Matrix.GeneralLinearGroup.map (n := Fin 3) ev
  have ha : f A = 1 := by
    apply Units.ext
    change A.val.map ev = 1
    rw [A,folded,FreeGroup.lift_apply_of]
    change (diagonal ![-T (-1),-t,1]).map ev = _
    ext x y
    fin_cases x <;> fin_cases y <;> norm_num [ev,t,eval₂_T,Matrix.one_apply]
  have he : f (atom k) = f E := by simp [atom,ha]
  right
  change (f (atom k)).val *ᵥ line i = _
  rw [he]
  change E.val.map ev *ᵥ line i = _
  rw [E_val]
  funext x
  fin_cases x <;>
    norm_num [line,mulVec,dotProduct,Fin.sum_univ_three,ev,t,LaurentNorm.s,eval₂_T] <;> ring

private theorem segment_line (w : List ℤ) (i : ℤ) :
    Sends (w.map atom).prod i (if w.length % 2 = 0 then i else -1-i) := by
  induction w with
  | nil => left; simp [act]
  | cons k w ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons]
    have h := (atom_line k _).mul ih
    split_ifs at h ⊢ <;> first | exact h | omega | simpa using h

private theorem path_line (l : List (List ℤ)) (n : ℤ) :
    Sends (matrixPath l) n (height l n) := by
  induction l with
  | nil => left; simp [matrixPath,act,height]
  | cons w l ih =>
    have h := (segment_line w _).mul ((swap_line _).mul ih)
    rw [height]
    change Sends ((w.map atom).prod * swap * matrixPath l) _ _
    rw [mul_assoc]
    convert h using 1
    split <;> omega

/-- The height test applies to all matrix paths, including unreduced ones. -/
theorem height_eq {l : List (List ℤ)} (he : matrixPath l = 1) (n : ℤ) :
    height l n = n := by
  have h := path_line l n
  rw [he] at h
  simp [Sends,act] at h
  rcases h with h|h <;> have h₀ := congrFun h 0 <;> have h₂ := congrFun h 2 <;>
    simp [line] at h₀ h₂ <;> omega

theorem faithful_iff_height_and_ties :
    Faithful ↔ ∀ l, Reduced l → 10 ≤ l.length → l.length % 2 = 0 →
      (∀ n, height l n = n) → ForcedTies l → matrixPath l ≠ 1 := by
  rw [faithful_iff_forced_ties]
  exact ⟨fun h l hr hl hp _ => h l hr hl hp,fun h l hr hl hp ht he =>
    h l hr hl hp (height_eq he) ht he⟩

end
end Burau4.TurnCollection

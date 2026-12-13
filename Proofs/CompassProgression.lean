import Proofs.CompassPump

/-! The same displacement can be added any number of times.
At stage k the scale denominator grows by k times the shift.
The numerator of the approximation error stays unchanged. -/
namespace Burau4.Compass
noncomputable section

def stride (N i j x : ℕ) := x - contract N i j x

def grow (N i j k : ℕ) (l : Runs) : Runs :=
  l.map fun p => (p.1,p.2 + k*(6*stride N i j (p.2/6)))

variable {N B i j x : ℕ} {l : Runs}

theorem Shift.grow_close (h : Shift N B i j) (hb : bucket N B i x = bucket N B j x)
    (k : ℕ) : Band (N+(k+1)*(j-i)) (N+k*(j-i)) B
      (x+k*stride N i j x) (x+(k+1)*stride N i j x) := by
  let t := j-i
  let d := stride N i j x
  have he := h.close hb
  have hs : N*d + N*contract N i j x = N*x := by
    rw [← Nat.mul_add,show d + contract N i j x = x from Nat.sub_add_cancel (h.contract_le _)]
  have ht : (N-(j-i))*x + t*x = N*x := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (show t ≤ N by unfold t; have := h.le; have := h.small; omega)]
  have ha : (N+(k+1)*t)*(x+k*d) + N*d = (N+k*t)*(x+(k+1)*d) + t*x := by ring
  change Band (N+(k+1)*t) (N+k*t) B (x+k*d) (x+(k+1)*d)
  unfold Band at he ⊢
  omega

theorem Shift.grow_track (h : Shift N B i j) (hb : SameBox N B i j l) (k : ℕ) :
    Track (N+(k+1)*(j-i)) (N+k*(j-i)) B (grow N i j k l) (grow N i j (k+1) l) := by
  unfold Track grow
  rw [List.forall₂_map_right_iff,List.forall₂_map_left_iff,List.forall₂_same]
  intro p hp
  have he := h.grow_close (hb p hp) k
  dsimp only
  rw [mul_left_comm k 6,mul_left_comm (k+1) 6,Nat.add_mul_div_left _ _ (by decide : 0 < 6),
    Nat.add_mul_div_left _ _ (by decide : 0 < 6)]
  exact ⟨rfl,by omega,he⟩

theorem Shift.grow_one (h : Shift N B i j) (k : ℕ) :
    Band (N+(k+1)*(j-i)) (N+k*(j-i)) B 1 1 := by
  simp only [Band,mul_one,Nat.succ_mul]
  have := h.le
  omega

theorem grow_zero (N i j : ℕ) (l : Runs) : grow N i j 0 l = l := by simp [grow]

theorem grow_length (h : Shift N B i j) (l : Runs) (k : ℕ) :
    (writeRuns (grow N i j k l)).length + k*(shorter N i j l).length =
      (k+1)*(writeRuns l).length := by
  induction l with
  | nil => simp [grow,shorter,writeRuns]
  | cons p l ih =>
    rw [show grow N i j k (p::l) = (p.1,p.2 + k*(6*stride N i j (p.2/6))) ::
      grow N i j k l from rfl,write_cons,shorter_cons,write_cons]
    simp only [List.length_append,List.length_replicate,mul_add]
    have he : 6*stride N i j (p.2/6) + shrink N i j p.2 = p.2 := by
      unfold stride shrink
      have := h.contract_le (p.2/6)
      omega
    have hh := congrArg (k * ·) he
    rw [mul_add] at hh
    rw [Nat.succ_mul k p.2]
    omega


/-- Both tests propagate along one ray from any sufficiently large
solution. The increase per step is exactly the amount contracted. -/
theorem progression (l : Runs) (hl : ∃ p ∈ l, runBound l.length ≤ p.2) :
    ∃ N i j s, 0 < s ∧ (shorter N i j l).length + s = (writeRuns l).length ∧
      (pencil (writeRuns l) 0 0 = 0 → pencil (shorter N i j l) 0 0 = 0) ∧
      (Square (writeRuns l) → (writeRuns l).length % 2 = 1 → Square (shorter N i j l)) ∧
      ∀ k, let w := writeRuns (grow N i j k l)
           w.length = (writeRuns l).length + k*s ∧
           w.length % 2 = (writeRuns l).length % 2 ∧
           (pencil (writeRuns l) 0 0 = 0 → pencil w 0 0 = 0) ∧
           (Square (writeRuns l) → (writeRuns l).length % 2 = 1 → Square w) := by
  obtain ⟨N,B,i,j,h,hb,hd,he⟩ := good_shift l
  obtain ⟨p,hp,hn⟩ := hl
  have ht := h.track hb
  have hl : (shorter N i j l).length < (writeRuns l).length := by
    refine lt_of_le_of_ne (h.length l).1 (fun e => ?_)
    have := (h.length l).2 e p hp; omega
  let s := (writeRuns l).length - (shorter N i j l).length
  have hs : (shorter N i j l).length + s = (writeRuns l).length := Nat.add_sub_of_le hl.le
  refine ⟨N,i,j,s,by omega,hs,h.le_one.corner ht hd,h.le_one.square ht hd,?_⟩
  intro k
  dsimp only
  have len (k : ℕ) : (writeRuns (grow N i j k l)).length =
      (writeRuns l).length + k*s := by
    have hh := grow_length h l k
    have ha := congrArg (k * ·) hs
    rw [mul_add] at ha
    rw [Nat.succ_mul] at hh
    omega
  induction k with
  | zero => simp [grow_zero]; exact fun hu _ => hu
  | succ k ih =>
    have hg := h.grow_track hb k
    have hw : 2*((grow N i j k l).length*(13*B)) < N+k*(j-i) := by
      rw [show (grow N i j k l).length = l.length from List.length_map _]
      omega
    exact ⟨len _,hg.data.2.trans ih.2.1,fun hz => (h.grow_one k).corner hg hw (ih.2.2.1 hz),
      fun hu ho => (h.grow_one k).square hg hw (ih.2.2.2 hu ho) (ih.2.1.trans ho)⟩

end
end Burau4.Compass

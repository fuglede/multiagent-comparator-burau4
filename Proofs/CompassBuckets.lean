import Proofs.CompassRoundRun

/-! Find a common shortening by simultaneous approximation.
B+1 samples in B boxes guarantee a repeated box. -/
namespace Burau4.Compass
noncomputable section

def bucket (N B k x : ℕ) := (k*x % N) / B

structure Shift (N B i j : ℕ) : Prop where
  pos : 0 < B
  small : B < N
  lt : i < j
  le : j ≤ B

variable {N B i j x : ℕ}

def contract (N i j x : ℕ) := x + i*x/N - j*x/N

theorem Shift.le_one (h : Shift N B i j) : Band (N-(j-i)) N B 1 1 := by
  obtain ⟨_,_,_,_⟩ := h
  simp only [Band,mul_one]
  omega

theorem Shift.contract_le (h : Shift N B i j) (x : ℕ) : contract N i j x ≤ x := by
  have := Nat.div_le_div_right (c := N) (Nat.mul_le_mul_right x h.lt.le)
  unfold contract
  omega

theorem Shift.contract_lt (h : Shift N B i j) (hx : N ≤ x) : contract N i j x < x := by
  have hn := h.pos.trans h.small
  have hh := Nat.mul_le_mul_right x h.lt
  rw [Nat.succ_mul] at hh
  have ht : i*x/N + 1 ≤ j*x/N :=
    (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.succ_mul]; have := Nat.div_mul_le_self (i*x) N; omega)
  unfold contract
  omega

theorem Shift.close (h : Shift N B i j) (hb : bucket N B i x = bucket N B j x) :
    Band (N-(j-i)) N B x (contract N i j x) := by
  have hn := h.pos.trans h.small
  have hj := h.le.trans h.small.le
  have hl : j*x/N ≤ x := by
    have := Nat.mul_div_le (j*x) N
    exact Nat.le_of_mul_le_mul_left (this.trans (Nat.mul_le_mul_right x hj)) hn
  have hs : (N-(j-i))*x + j*x = N*x + i*x := by
    rw [← Nat.add_mul,← Nat.add_mul,show N-(j-i)+j = N+i by have := h.lt; omega]
  have hi := Nat.mod_add_div (i*x) N
  have hk := Nat.mod_add_div (j*x) N
  have hr := Nat.mod_add_div (i*x%N) B
  unfold bucket at hb
  rw [hb] at hr
  have := Nat.mod_add_div (j*x%N) B
  have := Nat.mod_lt (i*x%N) h.pos
  have := Nat.mod_lt (j*x%N) h.pos
  have hd : N * contract N i j x + N * (j*x/N) = N*x + N*(i*x/N) := by
    rw [← Nat.mul_add,← Nat.mul_add,contract,Nat.sub_add_cancel (hl.trans (Nat.le_add_right _ _))]
  unfold Band
  omega

def SameBox (N B i j : ℕ) (l : List (Bool × ℕ)) :=
  ∀ p ∈ l, bucket N B i (p.2/6) = bucket N B j (p.2/6)

theorem boxes (l : List (Bool × ℕ)) (M B : ℕ) (hm : 1 < M) (hb : B = M^l.length) :
    ∃ i j, Shift (M*B) B i j ∧ SameBox (M*B) B i j l := by
  have hp : 0 < B := by rw [hb]; positivity
  have hn : B < M*B := by simpa using Nat.mul_lt_mul_of_pos_right hm hp
  let f (k : Fin (B+1)) (a : Fin l.length) : Fin M :=
    ⟨bucket (M*B) B k (l[a].2/6), (Nat.div_lt_iff_lt_mul hp).mpr
      (Nat.mod_lt _ (hp.trans hn))⟩
  have he (k t : Fin (B+1)) (hlt : k < t) (hf : f k = f t) :
      Shift (M*B) B k t ∧ SameBox (M*B) B k t l := by
    refine ⟨⟨hp,hn,hlt,Nat.le_of_lt_succ t.isLt⟩,?_⟩
    intro p h
    obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem h
    exact congrArg Fin.val (congrFun hf ⟨a,ha⟩)
  obtain ⟨k,t,hne,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [hb])
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨_,_,he _ _ h hf⟩
  · exact ⟨_,_,he _ _ h hf.symm⟩

end
end Burau4.Compass

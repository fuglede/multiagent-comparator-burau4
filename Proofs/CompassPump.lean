import Proofs.CompassRoundWord

/-! A single contraction preserves both kinds of polynomial zero.
No comparator target or minimality assumption is needed for this step. -/
namespace Burau4.Compass
open Polynomial
noncomputable section

variable {A N B : ℕ} {l r : Runs}

theorem Band.corner (h : Band A N B 1 1) (hb : Track A N B l r)
    (hd : 2*(l.length*(13*B)) < N) (hz : pencil (writeRuns l) 0 0 = 0) :
    pencil (writeRuns r) 0 0 = 0 := by
  have he := h.matrix hb 0 0
  rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,hz,mul_zero] at he
  exact (mul_eq_zero.mp (he.transfer Near.zero hd)).resolve_left (pow_ne_zero _ disc_ne)

theorem Band.square (h : Band A N B 1 1) (hb : Track A N B l r)
    (hd : 2*(l.length*(13*B)) < N)
    (hs : Square (writeRuns l)) (ho : (writeRuns l).length % 2 = 1) :
    Square (writeRuns r) := by
  have hc := hb.data.1.mpr hs.closed
  have hi := hb.data.2.trans ho
  have he := (h.matrix hb).trace
  rw [Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,
    (trace_iff hs.closed ho).mpr hs.eq] at he
  have ht := he.transfer (h.target hb hs.closed) hd
  exact ⟨hc,by omega,(trace_iff hc hi).mp (mul_left_cancel₀ (pow_ne_zero _ disc_ne) ht)⟩

def runBound (k : ℕ) := 6*(26*k+2)^(k+1)

theorem good_shift (l : Runs) :
    ∃ N B i j, Shift N B i j ∧ SameBox N B i j l ∧
      2*(l.length*(13*B)) < N ∧ runBound l.length = 6*N := by
  let M := 26*l.length + 2
  let b := M^l.length
  have hm : 1 < M := by unfold M; omega
  have hp : 0 < b := by unfold b; positivity
  obtain ⟨i,j,h,hb⟩ := boxes l M b hm rfl
  have hd : 2*(l.length*(13*b)) < M*b := by
    unfold M
    rw [add_mul,mul_left_comm l.length 13,mul_assoc 26]
    omega
  exact ⟨_,_,_,_,h,hb,hd,by rw [runBound,pow_succ']⟩

theorem contraction (l : Runs) :
    ∃ w : List Bool, w.length ≤ (writeRuns l).length ∧
      (w.length = (writeRuns l).length → ∀ p ∈ l, p.2 < runBound l.length) ∧
      w.length % 2 = (writeRuns l).length % 2 ∧
      (pencil (writeRuns l) 0 0 = 0 → pencil w 0 0 = 0) ∧
      (Square (writeRuns l) → (writeRuns l).length % 2 = 1 → Square w) := by
  obtain ⟨N,B,i,j,h,hb,hd,he⟩ := good_shift l
  have ht := h.track hb
  refine ⟨_,(h.length l).1,?_,ht.data.2,h.le_one.corner ht hd,h.le_one.square ht hd⟩
  rw [he]
  exact (h.length l).2

def ShortestCorner (w : List Bool) :=
  ∀ r : List Bool, pencil r 0 0 = 0 → w.length ≤ r.length

theorem ShortestCorner.runs {l : Runs} (hm : ShortestCorner (writeRuns l))
    (hz : pencil (writeRuns l) 0 0 = 0) : ∀ p ∈ l, p.2 < runBound l.length := by
  obtain ⟨w,hw,he,_,hc,_⟩ := contraction l
  exact he (le_antisymm hw (hm _ (hc hz)))

theorem Shortest.runs {l : Runs} (hm : Shortest (writeRuns l))
    (hs : Square (writeRuns l)) (ho : (writeRuns l).length % 2 = 1) :
    ∀ p ∈ l, p.2 < runBound l.length := by
  obtain ⟨w,hw,he,hi,_,hc⟩ := contraction l
  exact he (le_antisymm hw (hm _ (hc hs ho) (hi.trans ho)))

end
end Burau4.Compass

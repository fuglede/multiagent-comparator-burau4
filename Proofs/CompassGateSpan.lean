import Proofs.CompassGateLast

/-! Opposite Laurent ends pay for complementary signs at a unit power. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open Col

def Span (v : Col) (h : ℤ) := ∃ i j, State v i ∧ State v.dual j ∧ i+j=h+1

variable {v : Col} {i j h k : ℤ} {n : ℕ}

theorem Span.more (a : Span v h) (n : ℕ) : Span (Col.run n v) (h+2*n) := by
  obtain ⟨i,j,b,c,t⟩ := a
  exact ⟨_,_,b.more n,by rw [dual_run]; exact c.more n,by omega⟩

theorem Span.start (hn : 0<n) : Span (Col.run n origin) (2*n) := by
  have a : State (Col.step origin) 1 := by
    obtain ⟨x,c⟩ := dominated (v := origin) (cap_zero _) peak_one
    exact ⟨x,cap_zero _,c⟩
  have b : State (Col.step origin).dual 2 := by
    rw [dual_step]
    have e : Col.Peak origin.dual.c 1 := by simpa [origin,Col.dual] using peak_T 1
    have y : Col.Cap origin.dual.y 0 := by simp [origin,Col.dual]; exact cap_zero _
    obtain ⟨x,c⟩ := dominated y e
    exact ⟨x,by simp [Col.step,Col.dual,origin]; exact cap_zero _,c⟩
  have s : Span (Col.step origin) 2 := ⟨_,_,a,b,by decide⟩
  cases n with
  | zero => omega
  | succ n =>
    rw [Col.run,Function.iterate_succ_apply,show 2*((n+1:ℕ):ℤ)=2+2*n by omega]
    exact s.more n

theorem rise (a : State v h) : State (Col.step (change 1 v)) (1+h+1) := by
  obtain ⟨x,c⟩ := dominant (v := change 1 v) (a.x.shift 1) a.c.cap (by omega)
  exact ⟨x,(a.y.shift (-1)).mono (by omega),c⟩

theorem fall (a : State v h) : State (Col.step (change (-1) v)) (h+1) := by
  obtain ⟨x,c⟩ := dominated (v := change (-1) v) ((a.x.shift (-1)).cap.mono (by omega)) a.c
  exact ⟨x,(a.y.shift 1).mono (by omega),c⟩

theorem Span.unit (a : Span v h) (hk : k=1 ∨ k= -1) :
    Span (Col.step (change k v)) (h+3) := by
  obtain ⟨i,j,b,c,t⟩ := a
  have e : (Col.step (change k v)).dual = Col.step (change (-k) v.dual) := by
    rw [dual_step,show (change k v).dual=change (-k) v.dual from dual_pivot true _ _]
  rcases hk with rfl|rfl
  · exact ⟨_,_,rise b,by rw [e]; exact fall c,by omega⟩
  · exact ⟨_,_,fall b,by rw [e,neg_neg]; exact rise c,by omega⟩


variable {x : F2}

theorem Span.block (a : Span (look i x) h) (e : Crest.flip i j=true)
    (hj : j≠0) (hk : k=1 ∨ k= -1) :
    Span (look j (crossGen^j*(axisGen^k*x))) (h+2*|j|+1) := by
  have t : Crest.power j k=1 ∨ Crest.power j k= -1 := by
    unfold Crest.power; split <;> omega
  rw [last_pivot i _ _ _ e,show j.natAbs=j.natAbs-1+1 by omega,Col.run,
    Function.iterate_succ_apply,show h+2*|j|+1=h+3+2*((j.natAbs-1:ℕ):ℤ) by
      rw [abs_eq_max_neg]; omega]
  exact (a.unit t).more _

theorem Span.width_eq (a : Span (look i x) h) :
    X x 2 2 ≠ 0 ∧ width (X x 2 2)=h := by
  have e : (look i x).c=X x 2 2 := by unfold look; split <;> rfl
  obtain ⟨r,s,f,g,t⟩ := a
  have q : Col.Peak (invert (X x 2 2)) (s-1) := by
    have u := g.c.shift (-1)
    rw [Col.dual,e,← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul,
      show -1+s=s-1 by omega] at u
    exact u
  rw [← e]
  refine ⟨f.c.ne,?_⟩
  rw [width,f.c.high_eq,e,q.high_eq]
  omega
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate

import Proofs.CompassSignalEnergy

/-! Every positive integer-index product has a finite fiber, with an explicit squared radius. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

def ascent (p : List ℤ) : Walk := p.map (fun i => (i,true))
def stats (p : List ℤ) := count (ascent p)

theorem action_ascent (p : List ℤ) : action (FreeGroup.mk (ascent p)) = pathM p := by
  induction p with
  | nil => exact map_one action
  | cons i p ih =>
    change action (FreeGroup.mk ((i,true)::ascent p)) = _
    rw [mk_pos,map_mul,action_of,ih,pathM_cons]

theorem run_ascent {p q : List ℤ} :
    run (ascent p) = run (ascent q) ↔ pathM p = pathM q := by
  rw [run_eq,action_ascent,action_ascent]

theorem stats_cons (i : ℤ) (p : List ℤ) : stats (i::p) = up i (stats p) := rfl
theorem stats_sum (p : List ℤ) : (stats p).a = p.sum := by
  induction p with
  | nil => rfl
  | cons i p ih => simp [stats_cons,up,ih]

theorem stats_equal {p q : List ℤ} (h : pathM p = pathM q) : stats p = stats q :=
  equal_count (run_ascent.mpr h)

def stairs : List ℤ → List ℤ
  | [] => []
  | i::p => (i+2*p.sum) :: stairs p

theorem stairs_injective : Function.Injective stairs := by
  intro p
  induction p with
  | nil => intro q h; cases q <;> simp [stairs] at h ⊢
  | cons i p ih =>
    rintro (_|⟨j,q⟩) h
    · simp [stairs] at h
    · obtain ⟨he,hq⟩ := List.cons.inj h
      obtain rfl := ih hq
      exact congrArg (· :: p) (add_right_cancel he)

theorem length_stairs (p : List ℤ) : (stairs p).length = p.length := by
  induction p <;> simp [stairs, *]

def normSq : List ℤ → ℤ
  | [] => 0
  | i::l => normSq l + i^2

theorem energy_stairs (p : List ℤ) : energy (ascent p) = normSq (stairs p) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change energy (ascent p) + (i+2*(stats p).a)^2 = _
    rw [ih,stats_sum,stairs,normSq]

theorem norm_equal {p q : List ℤ} (h : pathM p = pathM q) :
    normSq (stairs p) = normSq (stairs q) := by
  rw [← energy_stairs,← energy_stairs]
  exact equal_energy (run_ascent.mpr h)

theorem norm_nonneg (p : List ℤ) : 0 ≤ normSq p := by
  induction p with
  | nil => exact le_rfl
  | cons i p ih => exact add_nonneg ih (sq_nonneg _)

theorem finite_ball (n : ℕ) (E : ℤ) :
    {l : List ℤ | l.length = n ∧ normSq l ≤ E}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List ℤ)).subset
    exact fun _ h => List.length_eq_zero_iff.mp h.1
  | succ n ih =>
    have hf : (Set.Icc (-E-1) (E+1)).Finite := by
      apply (Set.finite_range (fun j : Fin ((2*E+3).toNat) => (j.val : ℤ)-E-1)).subset
      rintro i ⟨hl,hu⟩
      exact ⟨⟨(i+E+1).toNat,by omega⟩,by simp; omega⟩
    apply ((hf.prod ih).image
      (fun x => x.1 :: x.2)).subset
    rintro (_|⟨i,l⟩) ⟨hl,he⟩
    · simp at hl
    · rw [normSq] at he
      refine ⟨(i,l),⟨?_,?_,?_⟩,rfl⟩
      · exact ⟨by nlinarith [norm_nonneg l,sq_nonneg (i+1)],
          by nlinarith [norm_nonneg l,sq_nonneg (i-1)]⟩
      · simpa using hl
      · exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) he

theorem finite_fiber (p : List ℤ) : {q : List ℤ | pathM q = pathM p}.Finite := by
  apply Set.Finite.of_finite_image (f := stairs) _ stairs_injective.injOn
  apply (finite_ball p.length (normSq (stairs p))).subset
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨(length_stairs q).trans (pathM_length hq),(norm_equal hq).le⟩

end
end Burau4.Compass.Signal

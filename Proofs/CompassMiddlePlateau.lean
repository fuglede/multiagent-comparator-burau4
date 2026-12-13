import Proofs.CompassMiddleVariation

/-! If a first difference has support at most two, all nonzero coefficients agree. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {f : R} {h l : ℤ}

theorem extreme_support (t : TurnDegrees.Ends f h l) :
    h ∈ f.coeff.support ∧ -l ∈ f.coeff.support ∧
    ∀ i ∈ f.coeff.support, -l ≤ i ∧ i≤h := by
  refine ⟨Finsupp.mem_support_iff.mpr (coeff_ne t.hi),
    Finsupp.mem_support_iff.mpr (by rw [← invert_apply]; exact coeff_ne t.lo),?_⟩
  have a : Mark f h _ := ⟨(show Col.Peak f h from t.hi).cap,rfl⟩
  have b : Mark (invert f) l _ := ⟨(show Col.Peak (invert f) l from t.lo).cap,rfl⟩
  intro i hi
  have n := Finsupp.mem_support_iff.mp hi
  constructor
  · by_contra! r
    exact n (by simpa using b.above (-i) (by omega))
  exact le_of_not_gt (fun z => n (a.above i z))

theorem plateau (t : TurnDegrees.Ends f h l) (d : (f-T 1*f).coeff.support.card≤2) :
    ∀ i ∈ f.coeff.support, f.coeff i=f.coeff (-l) := by
  have b : TurnDegrees.Ends (f-T 1*f) (1+h) l := by
    rw [sub_eq_add_neg]
    convert t.add ((ends_T 1).mul t).neg (by omega) (by omega) using 1 <;> omega
  obtain ⟨a,u,_⟩ := extreme_support b
  have r := (measure t).2.2.2
  have eq : ({1+h,-l} : Finset ℤ)=(f-T 1*f).coeff.support := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      rw [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact a
      exact u
    rw [Finset.card_pair (by omega)]
    exact d
  have eqn (n : ℕ) (e : -l+n≤h) : f.coeff (-l+n)=f.coeff (-l) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have z : (f-T 1*f).coeff (-l+(n.succ:ℤ))=0 := by
        apply Finsupp.notMem_support_iff.mp
        rw [← eq,Finset.mem_insert,Finset.mem_singleton]
        omega
      rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,shift_coeff,sub_eq_zero,
        Nat.cast_succ,← add_assoc,add_sub_cancel_right] at z
      rw [Nat.cast_succ,← add_assoc,z,ih (by omega)]
  intro i hi
  have := (extreme_support t).2.2 i hi
  convert eqn (i+l).toNat (by omega) using 2
  omega

theorem mixed.lag (e : mixed f) : (sq f).coeff 1+2 ≤ (sq f).coeff 0 := by
  obtain ⟨⟨i,u⟩,⟨j,w⟩⟩ := e
  obtain ⟨h,l,t,_⟩ := finite_ends (show f≠0 by intro z; simp [z] at u)
  have c := card_bound (f-T 1*f)
  rw [lag_formula] at c
  by_contra! r
  have a := plateau t (by omega)
  rw [a i (Finsupp.mem_support_iff.mpr u.ne)] at u
  rw [a j (Finsupp.mem_support_iff.mpr w.ne')] at w
  omega

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle

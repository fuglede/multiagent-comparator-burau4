import Proofs.CompassCrestString

/-! A restriction on three successive levels yields a whole double coset of non-hits. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


open NormalizedReflectionFrame

variable {i k l r : ℤ} {x : F2}

theorem size {k : ℤ} (h : 3 ≤ |k|) (d : Bool) (j : ℤ) : Size d (power j k) := by
  rw [Size,abs_power]
  exact ⟨by omega,fun _ => h⟩

theorem Spaced.split (h : Spaced i k l r x) :
    3 ≤ |k| ∧ 3 ≤ |l| ∧ ∃ q p y, Path q p y ∧ (p=0 ∨ q=r) ∧
      Remembers p r l ∧ x = crossGen^(-i)*(axisGen^k*y) := by
  induction h with
  | start hi ho hk =>
    exact ⟨hk,hk,_,_,_,.start hi ho,.inl rfl,.inl rfl,mul_assoc _ _ _⟩
  | @prepend i j k l m r x _ hj hk back ih =>
    obtain ⟨hl,hm,q,p,y,a,b,t,rfl⟩ := ih
    have e : Safe (flip q (i-j)) (i-j).natAbs p (power (i-j) l) := by
      rcases b with hp|rfl
      · exact Safe.of_le (.inl hp)
      exact permitted t hj hm back
    refine ⟨hk,hl,_,_,_,a.more hj (size hl _ _) e,.inr rfl,remember q _ _ hl,?_⟩
    rw [generator,sub_eq_add_neg,zpow_add]
    simp only [mul_assoc]

theorem Spaced.reject (h : Spaced i k l r x) (hi : i≠0) (ho : i≠1) :
    ¬ accepts (vec x) := by
  obtain ⟨hk,_,_,_,_,a,_,_,rfl⟩ := h.split
  exact a.reject hi ho (size hk _ _)

theorem Spaced.no_hit (h : Spaced i k l r x) (hi : i≠0) (ho : i≠1)
    {u v : F2} (hu : u ∈ H) (hv : v ∈ H) : ¬ hit (u*x*v) :=
  fun e => h.reject hi ho ((accepts_both hu hv x).mp ((accepts_iff _).mpr (.start e)))

theorem Spaced.distinct (h : Spaced i k l r x) (hi : i≠0) (ho : i≠1)
    {u v w : F2} (hu : u ∈ H) (hv : v ∈ H) (hw : w ∈ H) :
    rho (foldFree (u*x*v)) ≠ rho (foldFree w) := by
  intro e
  apply h.no_hit hi ho hu hv
  rw [hit,cut,rho_eq.mpr e]
  exact hit_mem hw

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Crest

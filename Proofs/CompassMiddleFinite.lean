import Proofs.CompassMiddleDegrees

/-! Faithfulness is equivalent to finiteness of the first positive width beyond the gap. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {x : F2}

def shell := {x : F2 | closed x ∧ width (observable x)=4}

def seed : F2 := crossGen⁻¹*(axisGen*crossGen)*axisGen⁻¹

theorem seed_mem : seed ∈ shell := by
  constructor
  · simp [closed,seed,map_mul,map_inv,exchange_a,exchange_b,indexB]
  rw [seed,← zpow_neg_one axisGen,observable_right,← zpow_neg_one crossGen,observable_left,sharp]

theorem image_bound (hf : Faithful) : shell.Finite ∧ shell.ncard≤8 := by
  have t (x : shell) : ∃ c, HasCode x.val c := encode x.property.2
  choose f h using t
  have u : Function.Injective f := by
    intro x y he
    have a := h x
    rw [he] at a
    apply Subtype.ext
    exact faithful_iff_free.mp hf
      (rho_eq.mp (a.closed_read (h y) x.property.1 y.property.1))
  have := Finite.of_injective f u
  refine ⟨Set.finite_coe_iff.mp this,?_⟩
  have c := Nat.card_le_card_of_injective f u
  rw [Nat.card_eq_fintype_card (α:=Code)] at c
  exact c.trans (by decide)

theorem translate_seed (e : rho (foldFree x)=1) (n : ℕ) : x^n*seed ∈ shell := by
  have h : X (x^n*seed)=X seed := by
    rw [rho_eq,map_mul,map_pow,map_mul,map_pow,e,one_pow,one_mul]
  have z := closed_of_kernel (x:=x^n) (by rw [map_pow,map_pow,e,one_pow])
  have y : closed seed := seed_mem.1
  constructor
  · unfold closed
    rw [map_mul,index_mul,index_mul,z.1,z.2,y.1,y.2,zero_add]
    exact ⟨rfl,rfl⟩
  have a : observable (x^n*seed)=observable seed := by simp only [observable,Gate.tailCol,h]
  rw [a]
  exact seed_mem.2

theorem faithful_iff_finite : Faithful ↔ shell.Finite := by
  refine ⟨fun h => (image_bound h).1,fun t => faithful_iff_free.mpr ?_⟩
  apply (injective_iff_map_eq_one _).mpr
  intro x e
  have := t.to_subtype
  obtain ⟨m,n,r,h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨x^n*seed,translate_seed e n⟩ : shell))
  have w : x^m=x^n := mul_right_cancel (congrArg Subtype.val h)
  have s (a b : ℕ) (u : a < b) (v : x^a=x^b) : x=1 := by
    have z : x^(b-a)=1 := by
      apply mul_left_cancel (a:=x^a)
      rw [← pow_add,Nat.add_sub_of_le u.le,mul_one,v]
    exact (pow_eq_one_iff.mp z).resolve_right (by omega)
  rcases lt_or_gt_of_ne r with a|a
  · exact s _ _ a w
  exact s _ _ a w.symm

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle

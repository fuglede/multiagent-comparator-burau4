import Proofs.CompassIncidenceSolver

/-! Freely reduced Schreier words with a letter off the two vertex levels. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


theorem off_iff (w : Walk) :
    out w = [] ↔ ∀ i d, (i,d) ∈ w → i=0 ∨ i=1 := by
  induction w with
  | nil => simp [out]
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    rw [out]
    split
    next hi =>
      rw [ih]
      constructor
      · intro h j e hj
        rcases List.mem_cons.mp hj with hd|hd
        · rw [(Prod.mk.inj hd).1]; exact hi
        · exact h _ _ hd
      · exact fun h j e hj => h j e (List.mem_cons_of_mem _ hj)
    next hi =>
      exact iff_of_false (by simp) (fun h => hi (h i d (by simp)))

def schreier := FreeGroup.lift fun j : ℤ => generator j (-1)

theorem schreier_word (w : Walk) : schreier (FreeGroup.mk w) = Y w := by
  induction w with
  | nil => exact (map_one schreier).trans (map_one exchange).symm
  | cons p w ih =>
    obtain ⟨i,_|_⟩ := p
    · rw [mk_neg,map_mul,map_inv,ih,Y_cons]
      rw [schreier,FreeGroup.lift_apply_of,gen_inv]
      rfl
    · rw [mk_pos,map_mul,ih,Y_cons]
      rw [schreier,FreeGroup.lift_apply_of]
      rfl

theorem mem_iff {w : Walk} (hr : FreeGroup.IsReduced w) : Y w ∈ H ↔ out w = [] := by
  refine ⟨?_,fun h => ⟨w,h,rfl⟩⟩
  rintro ⟨v,hv,he⟩
  have hh : Y w = Y (FreeGroup.mk v).toWord := by
    rw [he,← schreier_word,← schreier_word,FreeGroup.mk_toWord]
  have hw := plain_inj hr FreeGroup.isReduced_toWord (exchange_injective hh)
  rw [hw,FreeGroup.toWord_mk,off_iff]
  intro i d hi
  exact (off_iff _).mp hv i d (FreeGroup.reduce.red.sublist.subset hi)

theorem all_coordinates (x : F2) :
    ∃ (w : Walk) (k : ℤ), FreeGroup.IsReduced w ∧ x = Y w * crossGen^k := by
  obtain ⟨w,k,hw,he⟩ := standard (exchange x)
  refine ⟨w,k,hw,?_⟩
  have e : exchange.comp exchange = MonoidHom.id F2 := by
    apply FreeGroup.ext_hom; intro i
    cases i
    · change exchange (exchange axisGen) = axisGen; rw [exchange_a,exchange_b]
    · change exchange (exchange crossGen) = crossGen; rw [exchange_b,exchange_a]
  have hu := congrArg exchange he
  rw [← MonoidHom.comp_apply,e,MonoidHom.id_apply,map_mul,map_zpow,exchange_a] at hu
  exact hu

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence

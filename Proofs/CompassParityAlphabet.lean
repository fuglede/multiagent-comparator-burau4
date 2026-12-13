import Proofs.CompassParityChain

/-! A countable free monoid and an arbitrary terminal power of the other generator. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame

theorem output_end (x : F2) (n : ℤ) : output (x*crossGen^n)=output x := by
  simp only [output,Gate.tailCol,map_mul,map_zpow,exchange_b,X_mul,axis_matrix]
  simp [diagonalStep]

variable {v w : Walk} {m n t u : ℤ}

theorem end_unique (hv : FreeGroup.IsReduced v) (hw : FreeGroup.IsReduced w)
    (a : Readable (Y v)) (b : Readable (Y w))
    (e : rho (foldFree (Y v*crossGen^m))=rho (foldFree (Y w*crossGen^n))) :
    v=w ∧ m=n := by
  have t := output_equal e
  rw [output_end,output_end] at t
  obtain rfl := recover_walk hv hw a b t
  rw [map_mul,map_mul,map_mul,map_mul,mul_right_inj] at e
  exact ⟨rfl,Gate.same_power (congrArg value (rho_eq.mpr e))⟩

theorem RegularWalk.end_unique (a : RegularWalk t v) (b : RegularWalk u w)
    (e : rho (foldFree (Y v*crossGen^m))=rho (foldFree (Y w*crossGen^n))) :
    v=w ∧ m=n :=
  Parity.end_unique a.reduced b.reduced a.readable b.readable e

def symbol (i : ℤ) : ℤ × Bool := (i,decide (¬2 ∣ i))

theorem alphabet (l : List ℤ) : RegularWalk 0 (l.map symbol) := by
  induction l with
  | nil => exact List.isChain_nil
  | cons i l ih =>
    cases l with
    | nil => exact List.isChain_singleton _
    | cons j l =>
      refine List.IsChain.cons_cons ?_ ih
      simp [link,symbol]
      split <;> omega

theorem infinite_monoid :
    Function.Injective (fun l : List ℤ => rho (foldFree
      ((l.map fun i => generator i (if 2 ∣ i then 1 else -1)).prod))) := by
  have f (l : List ℤ) : (l.map fun i => generator i (if 2 ∣ i then 1 else -1)).prod =
      Y (l.map symbol) := by
    induction l with
    | nil => exact (map_one exchange).symm
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons,ih,List.map_cons,Y_cons]
      simp [symbol,sign]; congr 1; split_ifs <;> omega
  intro l r e
  dsimp only at e
  rw [f,f] at e
  have h := (alphabet l).unique (alphabet r) e
  simpa [List.map_map,Function.comp_def,symbol] using congrArg (List.map Prod.fst) h

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

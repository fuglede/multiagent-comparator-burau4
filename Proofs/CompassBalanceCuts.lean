import Proofs.CompassBalanceGlobal

/-! Every pair of cyclic cuts in every Nielsen basis must stop at least one of the scans. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open NormalizedReflectionFrame Nielsen

theorem recover_walk {u v : Walk} (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v)
    (a : Readable (Y u)) (b : Readable (Y v)) (t : output (Y u)=output (Y v)) : u=v :=
  plain_inj hu hv (exchange_injective (a.decode b t))

theorem recover_passed {u v : Walk} (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v)
    (a : passed u) (b : passed v) (t : rho (foldFree (Y u))=rho (foldFree (Y v))) : u=v :=
  plain_inj hu hv (exchange_injective (passed_injective a b t))

def Stops (w : Walk) := ∀ p q u v : Walk, w=p++q → q++p=u++v →
    passed u=false ∨ passed (reverseSigns v)=false

theorem AllBases.stops {x : F2} (h : AllBases x) {w : Walk} (l : List Move)
    (t : reword l x = Y w) : Stops w := by
  rintro p q u v rfl e
  apply (h l (Y p)).cuts.stop
  rw [t,Y_append,inv_mul_cancel_left,← Y_append,e,Y_append,Y_reverse,inv_inv]

theorem FinalTest.stops {w : Walk} (f : FinalTest w) : Stops (Gate.testWord w) :=
  f.bases.stops [] rfl

theorem cuts_detect {w : Walk} (n : Y w≠1) (t : ¬Stops w) : rho (foldFree (Y w))≠1 :=
  fun e => t ((all_bases n e).stops [] rfl)

/-- A stopped scan is inconclusive, already on this short product. -/
example : passed [(1,false),(0,false),(0,false)]=false ∧
    rho (foldFree (Y [(1,false),(0,false),(0,false)]))≠1 := by
  refine ⟨by decide,?_⟩
  let u : Walk := [(1,false)]
  let v : Walk := [(0,false),(0,false)]
  have n : Y (u++v)≠1 := by
    intro e
    have s : Y (u++v) = Y [] := e.trans (map_one exchange).symm
    have g := plain_inj (v:=u++v) (w:=[]) (by simp [u,v,FreeGroup.isReduced_cons_cons]) (by simp) (exchange_injective s)
    exact (by decide : u++v≠[]) g
  apply cuts_detect (w:=u++v) n
  intro t
  exact (by decide : ¬ (passed u=false ∨ passed (reverseSigns v)=false)) (t [] _ u v rfl
    (List.append_nil _))

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance

import Proofs.CompassParityGrowth

/-! Two scans at just one end cannot reach a common letter of a kernel word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame

def opposite (p : Letter) : Letter := (p.1,!p.2)

variable {u v w : Walk} {b : Bool} {p : Letter}

theorem seen (b : Bool) (e : rho (foldFree (Y (u++v)))=1) :
    observed b v=observed b (reverseSigns u) := by
  have g : rho (foldFree (Y v))=rho (foldFree (Y (reverseSigns u))) := by
    rw [Y_reverse,map_inv,map_inv]
    rw [Y_append,map_mul,map_mul] at e
    exact (inv_eq_of_mul_eq_one_right e).symm
  rw [observed,observed,output_equal g]

theorem reverse_snoc (u : Walk) (p : Letter) :
    reverseSigns (u++[p])=opposite p :: reverseSigns u := by
  induction u with
  | nil => obtain ⟨_,_⟩ := p; rfl
  | cons q u ih =>
    obtain ⟨i,d⟩ := q
    rw [List.cons_append,reverseSigns,ih,List.cons_append]
    rfl

theorem overlap (a : succeeds b (p::v)=true)
    (c : succeeds b (opposite p::reverseSigns u)=true) :
    rho (foldFree (Y (u++p::v)))≠1 := by
  intro e
  have z := seen b e
  have g : observed b v=observed b (opposite p::reverseSigns u) := by
    rw [← reverse_snoc]
    apply seen
    simpa using e
  obtain ⟨i,j,x,y,r⟩ := rise a
  obtain ⟨k,l,s,t,f⟩ := rise c
  rw [z] at y
  rw [g] at x
  have := y.unique s
  have := x.unique t
  omega

def separated (w : Walk) := ∀ (b : Bool) (u : Walk) (p : Letter) (v : Walk), w=u++p::v →
    succeeds b (p::v)=false ∨ succeeds b (opposite p::reverseSigns u)=false

theorem separation (e : rho (foldFree (Y w))=1) : separated w := by
  rintro b u p v rfl
  by_cases a : succeeds b (p::v)=true
  · exact .inr (Bool.eq_false_iff.mpr fun c => overlap a c e)
  exact .inl (Bool.eq_false_iff.mpr a)

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

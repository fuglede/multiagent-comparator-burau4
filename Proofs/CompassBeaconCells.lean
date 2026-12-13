import Proofs.CompassBeaconFree

/-! Conjugators with different signed exponent sums always give a free pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

open Middle
variable {x y : F2}

theorem loop_word : loop=axisGen*crossGen⁻¹*axisGen⁻¹*crossGen := by
  simp [loop,color,generator,mul_assoc]

theorem equal_index (h : X (square x)=X (square y)) : Middle.indexB x=Middle.indexB y := by
  have a : X loop*X (y⁻¹*x)=X (y⁻¹*x)*X loop := by
    have t := congrArg (fun A : M => X y⁻¹*A*X x) h
    simp only [square,← X_mul] at t
    rw [← X_mul,← X_mul]
    convert t.symm using 2 <;> group
  have z := index_zero.mpr (commute_base a)
  rw [index_mul,show Middle.indexB y⁻¹= -Middle.indexB y by simp [Middle.indexB]] at z
  omega

theorem swap_square (x : F2) :
    exchange (square x)=(square (exchange x*(crossGen*axisGen⁻¹)))⁻¹ := by
  simp only [square,loop_word,map_mul,map_inv,exchange_a,exchange_b]
  group

theorem equal_other (h : X (square x)=X (square y)) :
    Middle.indexB (exchange x)=Middle.indexB (exchange y) := by
  have z : rho (foldFree (square x*(square y)⁻¹))=1 := by
    rw [map_mul,map_inv,map_mul,map_inv,rho_eq.mp h,mul_inv_cancel]
  have e : rho (foldFree (exchange (square x*(square y)⁻¹)))=1 :=
    (Nielsen.reword_ker [.swapBasis] _).mpr z
  rw [map_mul,map_inv,map_mul,map_inv,map_mul,map_inv,mul_inv_eq_one,
    swap_square,swap_square,map_inv,map_inv,map_inv,map_inv, _root_.inv_inj,← rho_eq] at e
  have := equal_index e
  rwa [index_mul,index_mul (exchange y),add_left_inj] at this

def address (x : F2) := (Middle.indexB (exchange x),Middle.indexB x)

theorem cells (h : address x≠address y) :
    Function.Injective ((rho.comp foldFree).comp (pair x y)) :=
  free_pair (fun e => h (Prod.ext (equal_other e) (equal_index e)))

theorem generators : square 1=Middle.seed⁻¹ ∧
    square (crossGen*axisGen⁻¹)=otherSeed⁻¹ := by
  simp only [square,loop_word,Middle.seed,otherSeed]
  constructor <;> group

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

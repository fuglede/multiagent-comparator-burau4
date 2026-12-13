import Proofs.ThreeCover
import Proofs.CubeWalk
import Proofs.Nielsen

/-! Four Nielsen substitutions read the four directions on the
three-by-three grid. Each contributes two integral coordinates. -/
namespace Burau4.ThreeCover
open CubeWalk Nielsen
local notation "F" => FreeGroup Bool

private def swaps := Move.swapBasis.substitute
private def plus := swaps.comp Move.leftMultiplySecond.substitute
private def minus := swaps.comp Move.leftMultiplySecondInverse.substitute

private theorem fixed (φ : F →* F) (x : cover) : shift (φ x) = 0 :=
  congrArg Multiplicative.toAdd (kills_shift
    (SemidirectProduct.rightHom.comp (walk.comp φ)) x)

private theorem add_weight (φ : F →* F) (x y : cover) (i : Fin 3) :
    weight (φ (↑(x*y) : F)) i = weight (φ x) i + weight (φ y) i := by
  rw [Subgroup.coe_mul,map_mul,weight_mul,fixed,add_zero]

def coordinates : cover →* Multiplicative (Fin 10 → ℤ) where
  toFun x := Multiplicative.ofAdd
    ![(endpoint x).toAdd.1, (endpoint x).toAdd.2,
      weight x 0,weight x 1,weight (swaps x) 0,weight (swaps x) 1,
      weight (plus x) 0,weight (plus x) 1,weight (minus x) 0,weight (minus x) 1]
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp [weight]
  map_mul' x y := by
    have hh (i : Fin 3) : weight (↑(x*y) : F) i = weight x i + weight y i :=
      add_weight (MonoidHom.id F) x y i
    have he : endpoint (↑(x*y) : F) = endpoint x * endpoint y := map_mul endpoint _ _
    apply Multiplicative.toAdd.injective
    funext i
    fin_cases i <;> simp only [add_weight,hh,he] <;> rfl

theorem coordinates_one (x : cover) (hx : rho (foldFree x) = 1) :
    coordinates x = 1 := by
  have hw (φ : F →* F) (h : rho (foldFree (φ x)) = 1) :
      weight (φ x) 0 = 0 ∧ weight (φ x) 1 = 0 :=
    ⟨weight_zero h (fixed φ x) _ (by decide),weight_zero h (fixed φ x) _ (by decide)⟩
  have hi : weight x 0 = 0 ∧ weight x 1 = 0 := hw (MonoidHom.id F) hx
  have hs := hw swaps ((reword_ker [.swapBasis] x).mpr hx)
  have hp := hw plus ((reword_ker [.leftMultiplySecond,.swapBasis] x).mpr hx)
  have hm := hw minus ((reword_ker [.leftMultiplySecondInverse,.swapBasis] x).mpr hx)
  apply Multiplicative.toAdd.injective
  funext i
  simp only [coordinates,MonoidHom.coe_mk,OneHom.coe_mk,
    endpoint_zero hx,hi.1,hi.2,hs.1,hs.2,hp.1,hp.2,hm.1,hm.2]
  fin_cases i <;> rfl

def columns : Fin 10 → Fin 10 → ℤ :=
  ![![3,0,-3,3,0,0,0,0,0,0],
    ![0,3,0,0,-3,3,0,0,0,0],
    ![0,3,0,0,0,-3,0,0,0,0],
    ![0,3,0,0,3,0,0,0,0,0],
    ![0,0,1,-2,-1,2,-1,-1,2,-1],
    ![0,0,1,-2,-1,-1,2,-1,-1,2],
    ![3,0,-2,1,2,-1,-1,2,-1,-1],
    ![0,0,2,-1,-2,4,1,-2,1,-2],
    ![0,0,2,-1,-2,-2,1,1,1,1],
    ![3,0,-1,2,4,-2,-2,1,-2,1]]


private theorem model (i : Fin 10) :
    (coordinates (basis i)).toAdd =
      let x := CubeWalk.step false
      let y := CubeWalk.step true
      let p := sample (Multiplicative.ofAdd (1,0) : XY) (Multiplicative.ofAdd (0,1)) i
      let u := (sample x y i).left.toAdd
      let v := (sample y x i).left.toAdd
      let s := (sample y (y*x) i).left.toAdd
      let t := (sample y (y⁻¹*x) i).left.toAdd
      ![p.toAdd.1,p.toAdd.2,u 0,u 1,v 0,v 1,s 0,s 1,t 0,t 1] := by
  have he (φ : F →* F) :
      walk (φ (basis i)) = sample (walk (φ (FreeGroup.of false)))
        (walk (φ (FreeGroup.of true))) i := on_basis (walk.comp φ) i
  simp only [coordinates,MonoidHom.coe_mk,OneHom.coe_mk,weight,he,on_basis walk,
    on_basis endpoint]
  simp only [plus,minus,swaps,MonoidHom.comp_apply,Move.substitute_of,
    Move.image,map_mul,map_inv]
  simp only [walk,endpoint,FreeGroup.lift_apply_of]
  rfl

theorem coordinate_basis (i : Fin 10) :
    (coordinates (basis i)).toAdd = columns i := by
  rw [model]
  fin_cases i <;> decide

end Burau4.ThreeCover

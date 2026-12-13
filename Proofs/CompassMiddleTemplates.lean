import Proofs.CompassMiddleShapes

/-! The norm of the two width-four shapes reduces the other two forms to a trinomial norm. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath Modes Resolve
noncomputable section

variable {x : F2} {v : Col} {f g p m : R}

def tile : R := -1+T 2+T 3+T 4
def tri : R := -1+T 2+T 3

def reverse (n : ℤ) (f : R) := T n*invert f
def model (n : ℤ) (f : R) (d : Bool) := if d then reverse n f else f

def Translate (f g : R) := ∃ i : ℤ, T i*f=g

theorem model_sq (n : ℤ) (f : R) (d : Bool) : sq (model n f d)=sq f := by
  cases d
  · rfl
  change sq (T n*invert f)=sq f
  rw [sq_shift,sq,show invert (invert f)=f by ext; simp [invert_apply],mul_comm]; rfl

theorem Translate.norm {n : ℤ} {d : Bool} (h : Translate f (model n g d)) : sq f=sq g := by
  obtain ⟨i,u⟩ := h
  rw [← sq_shift i f,u,model_sq]

theorem tiles (w : width (observable x)=4) : ∃ d, Translate (observable x) (model 4 tile d) := by
  obtain ⟨k,r,h⟩ := width_four w
  have t := r.eq
  rcases h with ⟨_,a,b,c,u,e⟩|⟨_,a,b,c,u,e⟩
  · refine ⟨false,k,?_⟩
    rw [a,b,c,u,e] at t
    change _=tile
    unfold tile
    simpa only [zero_smul,add_zero,one_smul,neg_one_smul,T_zero] using t
  refine ⟨true,k,?_⟩
  rw [a,b,c,u,e] at t
  rw [t]
  change _=reverse 4 tile
  simp only [zero_smul,add_zero,one_smul,neg_one_smul,T_zero,reverse,tile,
    map_add,map_neg,map_one,invert_T,mul_add,mul_neg,mul_one,← T_add]
  norm_num
  ring

theorem tile_norm : sq tile=1+1+Resolve.weight*sq tri := by
  simp only [sq,tile,tri,Resolve.weight,map_add,map_neg,map_one,invert_T,mul_add,add_mul,
    mul_neg,neg_mul,one_mul,mul_one,← T_add]
  norm_num
  ring

theorem tri_pair (h : Based v) (a : Col.plus v=Resolve.weight*p)
    (b : Col.minus v=Resolve.weight*m) (u : sq (Col.flat v)=sq tile) :
    sq p+sq m=1+sq tri := by
  rw [reduce_norm h.orbit a b,tile_norm,add_right_inj] at u
  have r := mul_left_cancel₀ Resolve.weight_peak.ne u
  linear_combination r

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Middle

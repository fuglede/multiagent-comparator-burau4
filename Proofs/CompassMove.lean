import Proofs.CompassSteps

/-! The six possible frame changes all realize the same two steps. -/
namespace Burau4.Compass
open ReflectionWords NormalizedReflectionFrame Polynomial
noncomputable section

theorem move (i : Color) (d : Bool) :
    u^(up i d) • ((reflection i).val * frame (next i d)) = frame i * step u d := by
  have hs : swap.val = !![0,1,0;1,0,0;0,0,1] := rfl
  rcases i with _|(_|_) <;> cases d <;>
    simp [hs,reflection_U,reflection_T,up,next,frame,step,uz,zu] <;>
    simp only [mul_assoc,mul_add,add_mul,mul_sub,sub_mul,mul_neg,neg_mul,
      one_mul,mul_one,uz,zu,show u * (z*z) = z by rw [← mul_assoc,uz,one_mul]] <;>
    (repeat' apply And.intro) <;> ring

end
end Burau4.Compass

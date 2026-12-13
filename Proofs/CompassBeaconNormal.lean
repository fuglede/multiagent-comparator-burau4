import Proofs.CompassBeaconChain

/-! Every two-generator word has an alternating expression with nonzero integer powers. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {r : Bool → F2} {i j : Bool} {g z : F2} {k : ℤ} {n : ℕ}

def Built (r : Bool → F2) (g : F2) := ∃ i j n, Chain r i j g n

theorem built_one (r : Bool → F2) : Built r 1 := ⟨_,_,_,.start true⟩

theorem Built.prepend (a : Built r g) (d : Bool) (t : k≠0) :
    Built r (square (r d)^k*g) := by
  obtain ⟨i,j,n,b⟩ := a
  cases b with
  | start => exact ⟨_,_,_,(Chain.start d).step t⟩
  | @step j g l n b u =>
    by_cases h : d=j
    · subst d
      rw [← mul_assoc,← zpow_add]
      by_cases c : k+l=0
      · rw [c,zpow_zero,one_mul]; exact ⟨_,_,_,b⟩
      exact ⟨_,_,_,b.step c⟩
    have e : d= !j := by cases d <;> cases j <;> simp_all
    subst d
    exact ⟨_,_,_,(b.step u).step t⟩

theorem build (r : Bool → F2) (g : F2) : Built r (word r g) := by
  rw [← FreeGroup.mk_toWord (x:=g)]
  induction g.toWord with
  | nil => rw [show FreeGroup.mk ([] : List (Bool × Bool))=1 from rfl,map_one]; exact built_one _
  | cons p w ih =>
    obtain ⟨d,s⟩ := p
    rw [word_cons]
    exact ih.prepend d (by cases s <;> decide)

theorem Chain.range (a : Chain r i j g n) : ∃ w, g=word r w := by
  induction a with
  | start => exact ⟨1,(map_one _).symm⟩
  | @step j g k n b _ ih =>
    obtain ⟨w,rfl⟩ := ih
    exact ⟨FreeGroup.of j^k*w,by rw [map_mul,map_zpow,word,FreeGroup.lift_apply_of]⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

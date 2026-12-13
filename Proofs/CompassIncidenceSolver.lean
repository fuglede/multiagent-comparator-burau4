import Proofs.CompassIncidencePrefix

/-! A test using only two Laurent entries, with a specific braid in case of success. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section


def accepts (p : Coord) := check (mass p / 3) p
def prefixFor (p : Coord) := route (mass p / 3) p false
def adjust (x : F2) := prod (prefixFor (vec x)) * x
def testBraid (x : F2) := candidate (adjust x)

theorem accepts_iff (p : Coord) : accepts p ↔ Reach p := check_iff _ _ le_rfl

theorem prefix_bound (p : Coord) : (prefixFor p).length ≤ mass p / 3 + 2 :=
  route_length _ _ _

theorem solves (x : F2) : accepts (vec x) ↔ hit (adjust x) := by
  rw [accepts_iff]
  refine ⟨fun h => ?_,fun h => (reach_iff x).mpr ⟨_,prod_mem _,h⟩⟩
  exact route_hit h (x := x) (d := false) rfl le_rfl

theorem eliminates_prefix (x : F2) : hit (adjust x) ↔ ∃ u ∈ H, hit (u*x) := by
  rw [← solves,accepts_iff,reach_iff]; rfl

theorem witness {x : F2} (hx : x ∉ H) (h : accepts (vec x)) :
    testBraid x ≠ 1 ∧ rho (testBraid x) = 1 := by
  apply certificate ((solves x).mp h)
  intro he
  exact hx (by simpa [adjust] using H.mul_mem (H.inv_mem (prod_mem (prefixFor (vec x)))) he)

theorem accepts_prefix {u : F2} (hu : u ∈ H) (x : F2) :
    accepts (vec (u*x)) ↔ accepts (vec x) := by
  rw [accepts_iff,accepts_iff,reach_prefix hu]

theorem hit_suffix {u : F2} (hu : u ∈ H) (x : F2) : hit (x*u) ↔ hit x := by
  have a := vertex_of_mem hu
  have hn := line_ne a
  unfold hit cut
  simp only [X_mul,Matrix.mul_apply,Fin.sum_univ_three,a.side.1,a.side.2,mul_zero,
    add_zero,← add_mul,mul_eq_zero,hn,or_false]

theorem accepts_suffix {u : F2} (hu : u ∈ H) (x : F2) :
    accepts (vec (x*u)) ↔ accepts (vec x) := by
  simp only [solves,eliminates_prefix,← mul_assoc,hit_suffix hu]

theorem accepts_both {u v : F2} (hu : u ∈ H) (hv : v ∈ H) (x : F2) :
    accepts (vec (u*x*v)) ↔ accepts (vec x) := by
  rw [accepts_suffix hv,accepts_prefix hu]

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence

import Proofs.CompassSpread

/-! On a closed path, visits and skipped translations complement one
another. The spread correction is exactly the dispersion of the three
reflection multiplicities. -/
namespace Burau4.Compass
open ReflectionWords
noncomputable section

def visits (i : Color) (r : List Bool) : ℤ × ℤ × ℤ :=
  let l := route i r
  (l.count i,l.count (next i true),l.count (next i false))

theorem visits_cons (i : Color) (d : Bool) (r : List Bool) :
    visits i (d::r) =
    let (a,b,c) := visits (next i d) r
    if d then (c+1,a,b) else (b+1,c,a) := by
  rcases i with _|(_|_) <;> cases d <;> simp [visits,route,next]

theorem visits_sum (i : Color) (r : List Bool) :
    let (a,b,c) := visits i r
    a+b+c = r.length := by
  induction r generalizing i with
  | nil => simp [visits,route]
  | cons d r ih =>
    have he := ih (next i d)
    rw [visits_cons]
    generalize visits (next i d) r = v at he ⊢
    obtain ⟨x,y,z⟩ := v
    dsimp only at he
    cases d <;> simp <;> omega

theorem loads (i : Color) (r : List Bool) :
    let (x,y,z) := misses r
    let (a,b,c) := visits i r
    c+z ≤ b+y ∧ b+y ≤ a+x ∧ a+x ≤ c+z+1 := by
  induction r generalizing i with
  | nil => simp [visits,route,misses]
  | cons d r ih =>
    have he := ih (next i d)
    rw [visits_cons,misses]
    generalize visits (next i d) r = v at he ⊢
    generalize misses r = m at he ⊢
    obtain ⟨x,y,z⟩ := m
    obtain ⟨a,b,c⟩ := v
    dsimp only at he
    cases d <;> simp <;> omega

theorem loads_closed (i : Color) {r : List Bool} (hr : Closed r) :
    let (x,y,z) := misses r
    let (a,b,c) := visits i r
    a+x = b+y ∧ b+y = c+z := by
  have he := loads i r
  have hm := misses_spec r
  have hv := visits_sum i r
  have := counts r
  unfold Closed at hr
  generalize visits i r = v at he hv ⊢
  generalize misses r = m at he hm ⊢
  obtain ⟨x,y,z⟩ := m
  obtain ⟨a,b,c⟩ := v
  dsimp only at he hm hv ⊢
  omega

def dispersion (i : Color) (r : List Bool) : ℤ :=
  let (a,b,c) := visits i r
  (a-b)^2 + (b-c)^2 + (c-a)^2

theorem spread_eq (i : Color) {r : List Bool} (hr : Closed r) :
    spread r = dispersion i r := by
  have he := loads_closed i hr
  unfold spread dispersion
  generalize visits i r = v at he ⊢
  generalize misses r = m at he ⊢
  obtain ⟨x,y,z⟩ := m
  obtain ⟨a,b,c⟩ := v
  dsimp only at he ⊢
  rw [show x-y = -(a-b) by omega,show y-z = -(b-c) by omega,show z-x = -(c-a) by omega]
  ring

theorem Square.visits_bound {r : List Bool} (h : Square r) (i : Color) :
    2*(r.length : ℤ) + 2*r.count false + dispersion i r ≤ 2*(r.count false : ℤ)^2 := by
  rw [← spread_eq i h.closed]
  exact h.spread_bound

end
end Burau4.Compass

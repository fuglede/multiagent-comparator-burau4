import Proofs.CompassSignalPolynomial

/-! The six counters agree exactly when the two Laurent signals differ by a multiple of the mask. -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Seven

private theorem pull {a b : ℤ} {n : ℕ} {f g : R}
    (h : delta^(n+1) ∣ ((a : R)+delta*f) - ((b : R)+delta*g)) :
    a = b ∧ delta^n ∣ f-g := by
  rw [pow_succ'] at h
  have hh := (delta_iff _).mp (dvd_trans (dvd_mul_right _ _) h)
  have hc (z : ℤ) : mom 0 (z : R) = z := by
    rw [show (z : R) = z • (1 : R) by simp,map_zsmul,m_zero]
    simp
  simp [sub_eq_zero,hc,(moments_mul _ _).1,(delta_iff _).mp (dvd_refl delta)] at hh
  subst b
  rw [add_sub_add_left_eq_sub,← mul_sub,mul_dvd_mul_iff_left delta_ne] at h
  exact ⟨rfl,h⟩

theorem jet_unique {s t : Counts} (h : delta^4 ∣ jetPart s - jetPart t) :
    s.a = t.a ∧ s.b = t.b ∧ s.c = t.c ∧ s.d = t.d := by
  have he (v : Counts) : jetPart v =
      (v.a : R) + delta*((v.b : R)+delta*((v.c : R)+delta*((v.d : R)+delta*0))) := by
    rw [jetPart]; ring
  rw [he,he] at h
  obtain ⟨a,h⟩ := pull (n := 3) h
  obtain ⟨b,h⟩ := pull (n := 2) h
  obtain ⟨c,h⟩ := pull (n := 1) h
  exact ⟨a,b,c,(pull (n := 0) h).1⟩

private abbrev K := QuadraticAlgebra ℤ (-1) (-1)
private def root : Kˣ := ⟨⟨0,1⟩,⟨-1,-1⟩,by rfl,by rfl⟩
private def ev : R →+* K := eval₂ (Int.castRingHom _) root

theorem cube_unique {s t : Counts} (h : cyclo ∣ cubePart s - cubePart t) :
    s.x = t.x ∧ s.y = t.y := by
  have ht : ev (T 1) = root.val := by rw [ev,eval₂_T,zpow_one]
  have hc : ev cyclo = 0 := by rw [cyclo,map_add,map_add,map_one,map_pow,ht]; rfl
  obtain ⟨q,hq⟩ := h
  have he := congrArg ev hq
  rw [map_sub,map_mul,hc,zero_mul,sub_eq_zero] at he
  simp only [cubePart,map_add,map_mul,map_intCast,ht] at he
  have ha := congrArg QuadraticAlgebra.re he
  have hb := congrArg QuadraticAlgebra.im he
  simp [root] at ha hb
  omega

private theorem compare_parts {m f g a b : R} (h : m ∣ f-g) (p : m ∣ f-a) (q : m ∣ g-b) :
    m ∣ a-b := by
  have he := dvd_sub h (dvd_sub p q)
  rwa [show f-g-(f-a-(g-b)) = a-b by ring] at he

theorem count_iff {u v : Walk} :
    count u = count v ↔ mask ∣ signal u - signal v := by
  refine ⟨mask_difference,fun h => ?_⟩
  have a := accurate u
  have b := accurate v
  obtain ⟨ha,hb,hc,hd⟩ := jet_unique
    (compare_parts (dvd_trans (dvd_mul_right _ _) h) a.1 b.1)
  obtain ⟨hx,hy⟩ := cube_unique (compare_parts (dvd_trans (dvd_mul_left _ _) h) a.2 b.2)
  exact Counts.mk.injEq .. |>.mpr ⟨ha,hb,hc,hd,hx,hy⟩

end
end Burau4.Compass.Signal

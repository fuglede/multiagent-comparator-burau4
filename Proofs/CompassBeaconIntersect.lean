import Proofs.CompassBeaconClassify

/-! Two distinct pole planes can have only peripheral powers in common. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col
noncomputable section

variable {x y u z g h : F2} {k l : ℤ}

theorem Travel.common (s : area x y z≠0) (a : Travel x y g k) (b : Travel u z h l)
    (e : X g=X h) : Thin h l := by
  apply b.project (cut x y) (cut_ne s)
  intro v
  have t := a.cut_eq v
  rw [move,e,a.weight.unique b.weight e] at t
  exact t

theorem pair_address {w : F2} (s : X (square x)≠X (square y)) (p : k≠0)
    (e : X (pair x y g)=X (square w^k)) : address w=address x ∨ address w=address y := by
  have q : Separated (fun d => if d then y else x) := by
    intro d; cases d
    · exact s
    exact s.symm
  obtain ⟨d,_,_,_,t⟩ := power_rigidity q p e
  cases d
  · exact .inl t
  exact .inr t

theorem intersection (s : area x y z≠0) (r : X (square u)≠X (square z))
    (e : X (pair x y g)=X (pair u z h)) :
    (g=1 ∧ h=1) ∨ ∃ (w : F2) (m : ℤ), m≠0 ∧ X (pair x y g)=X (square w^m) ∧
      (address w=address x ∨ address w=address y) ∧ address w=address u := by
  obtain ⟨_,a⟩ := travel_pair x y g
  obtain ⟨l,b⟩ := travel_pair u z h
  have t := Travel.common s a b e
  by_cases p : l=0
  · subst l
    exact .inl ⟨pair_trivial (area_sep s) (e.trans t.zero),pair_trivial r t.zero⟩
  obtain ⟨w,f⟩ := thin_pair r b.weight t
  have v := pair_address (area_sep s) p (e.trans f)
  refine .inr ⟨w,l,p,e.trans f,v,?_⟩
  rcases pair_address r p f with i|i
  · exact i
  exfalso
  apply s
  rw [i] at v
  rcases v with v|v
  · have c := congrArg Prod.fst v
    have d := congrArg Prod.snd v
    change horizontal z=horizontal x at c
    change vertical z=vertical x at d
    simp [area,c,d]
  have c := congrArg Prod.fst v
  have d := congrArg Prod.snd v
  change horizontal z=horizontal y at c
  change vertical z=vertical y at d
  simp [area,c,d]



theorem disjoint (s : area x y z≠0) (r : X (square u)≠X (square z))
    (p : address u≠address x) (q : address u≠address y)
    (e : X (pair x y g)=X (pair u z h)) : g=1 ∧ h=1 := by
  rcases intersection s r e with t|⟨_,_,_,_,a,b⟩
  · exact t
  rw [b] at a
  exact False.elim (a.elim p q)

theorem shared (s : area x y z≠0) (e : X (pair x y g)=X (pair x z h)) :
    ∃ k : ℤ, g=axisGen^k ∧ h=axisGen^k := by
  obtain ⟨k,a⟩ := travel_pair x y g
  obtain ⟨l,b⟩ := travel_pair x z h
  have t := a.weight.unique b.weight e
  subst l
  have c := a.mul (travel_power x y (-k))
  have d := b.mul (travel_power x z (-k))
  have u := Travel.common s c d (by rw [X_mul,X_mul,e])
  rw [add_neg_cancel] at u
  have f := u.zero
  rw [rho_eq,zpow_neg,map_mul,map_mul,map_inv,map_inv,map_one,map_one,mul_inv_eq_one] at f
  have v : area x z y≠0 := by
    rw [show area x z y= -area x y z by unfold area; ring]
    exact neg_ne_zero.mpr s
  refine ⟨k,free_pair (area_sep s) ?_,free_pair (area_sep v) ?_⟩
  · simp only [MonoidHom.comp_apply,rho_eq.mp e,map_zpow,pair_a]
    simpa only [map_zpow] using f
  simp only [MonoidHom.comp_apply,map_zpow,pair_a]
  simpa only [map_zpow] using f
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Beacon

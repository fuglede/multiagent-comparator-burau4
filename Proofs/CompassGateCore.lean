import Proofs.CompassGateTrim

/-! Any failure contains a consecutive subword with both ends exposed. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section


def Failure (w : Walk) := FreeGroup.IsReduced w ∧ fits w=false ∧ zero (Y w)

theorem trim_failure {w : Walk} (h : Failure w) :
    ∃ v : Walk, v <:+: w ∧ Trimmed v ∧ zero (Y v) := by
  classical
  have choices : ∃ n, ∃ v : Walk, v <:+: w ∧ Failure v ∧ v.length=n :=
    ⟨_,w,List.infix_refl _,h,rfl⟩
  obtain ⟨v,t,⟨r,o,z⟩,s⟩ := Nat.find_spec choices
  have min (u : Walk) (p : u <:+: v) (a : Failure u) : v.length ≤ u.length :=
    s.symm ▸ Nat.find_min' choices ⟨_,p.trans t,a,rfl⟩
  refine ⟨v,t,⟨r,?_,?_,?_⟩,z⟩
  · intro e; simp [e,fits] at o
  · rintro i d u rfl
    by_contra! e
    have low : i= -1 ∨ i=0 := by omega
    have p : u <:+: (i,d)::u := ⟨[(i,d)],[],by simp⟩
    have a : Left (Y [(i,d)]) := by
      rw [left_levels (by simp [FreeGroup.IsReduced])]
      rintro j b m
      rw [List.mem_singleton] at m
      rw [(Prod.mk.inj m).1]
      exact low
    have b : zero (Y ([(i,d)]++u)) := z
    rw [Y_append] at b
    rw [fits,ite_eq_left low] at o
    have := min u p ⟨r.infix p,o,strip_left a b⟩
    simp at this
  · rintro i d u rfl
    by_contra! e
    obtain ⟨a,b⟩ := inside_letter (i:=i) (by omega) d
    have p : u <:+: u++[(i,d)] := ⟨[],[(i,d)],rfl⟩
    have y : fits u=false := by
      apply Bool.eq_false_iff.mpr
      intro hu
      obtain ⟨l,g,q,y,f⟩ := (fits_iff _).mp hu
      have hh := (fits_iff _).mpr (show Ordered (u++[(i,d)]) from
        ⟨l,g++[(i,d)],by rw [q,List.append_assoc],y,by rw [out_append,f,a]; rfl⟩)
      simp [o] at hh
    rw [Y_append] at z
    have := min u p ⟨r.infix p,y,strip_right b z⟩
    simp at this

theorem faithful_iff_trimmed :
    Function.Injective rho ↔ ∀ w : Walk, Trimmed w → ¬zero (Y w) := by
  constructor
  · intro f w h e
    exact Bool.false_ne_true (h.reject.symm.trans ((faithful_iff_fits.mp f w h.reduced).mp e))
  intro e
  apply faithful_iff_fits.mpr
  intro w r
  refine ⟨fun z => ?_,fun t => ((ordered_iff r).mp ((fits_iff _).mp t)).zero⟩
  by_contra! a
  obtain ⟨v,_,h,u⟩ := trim_failure (w:=w) ⟨r,by simpa using a,z⟩
  exact e _ h u

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Gate

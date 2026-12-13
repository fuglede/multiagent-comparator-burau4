import Proofs.CompassUnitWalk

/-! The better aligned coordinate determines the sign even when both initial pairs cancel. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess
noncomputable section

variable {v : Col} {h s j k i : ℤ}

theorem Shape.align (a : Shape v h s j) (e : Col.Peak (T k*v.y) h) : s=k := by
  rcases a.y with z|g
  · exact (e.ne (by rw [z,mul_zero])).elim
  have t := (g.peak (by decide)).shift (k-s)
  rw [← mul_assoc,← T_add,sub_add_cancel] at t
  have := t.unique e
  omega

theorem Ordered.conflict (a : Ordered v h) (e : Ordered (pivot true k v) h) : False := by
  obtain ⟨s,j,u⟩ := a
  obtain ⟨r,l,t⟩ := e
  have x : Col.Peak (T (-k)*v.y) h := t.x.peak (by decide)
  have f := u.align x
  subst s
  have z : r= -k := by
    apply t.align
    change Col.Peak (T (-k)*(T k*v.x)) h
    rw [← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul]
    exact u.x.peak (by decide)
  subst r
  have jle := u.lead.peak.le t.behind
  have b : Col.Peak (T (-k)*(T k*v.x)+v.c) l := t.lead.peak
  rw [← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul] at b
  have := b.le u.behind
  omega

variable {b : Bool} {r w : Walk} {p q : Parity.Letter}

theorem uniform.higher (a : uniform b (p::w)) : height b w<height b (p::w) := by
  rw [a [] p w rfl]; omega

theorem uniform.head (a : uniform b (p::r)) (c : uniform b (q::w))
    (e : output (Y (p::r))=output (Y (q::w))) : p=q := by
  apply same_sign_level a.higher.le c.higher.le _ e
  by_contra n
  have z : changeDir p q=true := by
    cases t : p.2 <;> cases u : q.2 <;> simp [changeDir,Crest.flip,t,u,sign] at n ⊢
  have g : point p r=pivot true (disp p q) (point q w) := by
    rw [← z,point,point]; exact col_change _ _ _ _ e
  have t := a.ordered
  rw [g,same_height e] at t
  cases b
  · exact c.ordered.conflict (k:=disp p q) t
  simp only [Parity.side,ite_true,dual_pivot] at t
  exact c.ordered.conflict (k:=-disp p q) t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.UnitRise

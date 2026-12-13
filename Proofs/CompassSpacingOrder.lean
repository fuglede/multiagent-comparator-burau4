import Proofs.CompassReturnPeak

/-! A third-coefficient inequality excluding competing heads at any depth. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

def residueAt (v : Col) (s : ℤ) := T s*v.y+v.c

structure Order (v : Col) (h s j m n a r : ℤ) : Prop where
  c : Jet v.c h 1 m
  err : Jet (residueAt v s) j 1 n
  x : Jet (v.x+v.c) (j-2) (-a) (-r)
  le : j ≤ h
  tag : a=0 ∨ a=1
  compare : m≤n
  strict : m=n → j<h → (residueAt v s).coeff (j-2)<v.c.coeff (h-2)
  aux : m=n → a=1 → n≤r+(if j+1=h then 1 else 0)
  first : j=h → v.y=0 ∧ a=0 ∧ 0≤r

def Safe (v : Col) (h s : ℤ) := ∃ j m n a r, Order v h s j m n a r

variable {v : Col} {h i j k s m n a r : ℤ}

theorem Order.absent (d : Order v h s j m n a r) (l : j=h) :
    n=m ∧ (residueAt v s).coeff (j-2)=v.c.coeff (h-2) := by
  have t := d.err.next
  rw [residueAt,(d.first l).1,mul_zero,zero_add,l,d.c.next] at t
  exact ⟨t.symm,by rw [residueAt,(d.first l).1,mul_zero,zero_add,l]⟩

theorem Safe.head {b : Bool} {v w : Walk} {p q : Parity.Letter}
    (d : Safe (Parity.side b (point q w)) (height b (q::w)) s)
    (u : succeeds b (q::w)=true) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) : q=p := by
  obtain ⟨j,m,n,a,r,f⟩ := d
  by_contra l
  rcases f.le.eq_or_lt with g|g
  · have z := rival_reduced (succeeds_reduced u) l
    have d1 : height b (Parity.opposite p::q::w)<height b (q::w) := by
      rw [rival_height e,same_height e]; exact rises c
    have k : (Parity.opposite p).2=q.2 := by
      by_contra t; exact d1.not_ge (switch_rise z t (rises u).le).le
    have t := (Descent.delayed d1.le).1
    rw [straight_input k,(f.first g).1,mul_zero] at t
    exact t.ne rfl
  have x := f.c
  have y := f.err
  have z := f.x.mark.cap
  rw [residueAt] at y
  rw [← c_point] at x y z
  obtain ⟨_,r1,_,r2⟩ := agreement u c e l x y g (z.mono (by omega))
  have a1 := f.compare
  have a2 : m=n := by omega
  have t := (r2 a2).2
  rw [c_point] at t
  exact (f.strict a2 g).ne t

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing

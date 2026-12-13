import Proofs.CompassReturnHead

/-! At the last height peak either one error is ahead by two degrees, or the arithmetic constraints apply. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

open NormalizedReflectionFrame Flank
variable {b : Bool} {r p q : Parity.Letter} {u v w : Walk} {k h j a t m n f : ℤ}

def peakTest (b : Bool) (p q : Parity.Letter) (v : Walk) :=
  let c := observed b (q::v)
  let x := leadX b q v + c
  let e := errorAt b p q v
  let h := height b (q::v)
  let j := high e
  let a := c.coeff h
  let t := e.coeff j
  let m := c.coeff (h-1)
  let n := e.coeff (j-1)
  let f := x.coeff (j+1)
  ¬Col.Cap x (j+1) ∨ (budget a m (h-j) t n f ∧
    (f=0 → paired a m t n → paired a (c.coeff (h-2)) t (e.coeff (j-2))))

theorem last_peak (z : Terminal b u p q v) (g : Kernel (u++p::q::v)) :
    peakTest b p q v := by
  let c := observed b (q::v)
  let x := leadX b q v + c
  let e := errorAt b p q v
  let h := height b (q::v)
  let j := high e
  by_cases l : Col.Cap x (j+1)
  · right
    obtain ⟨i,_,f,_⟩ := finite_ends (error_ne b p q v)
    have y : Col.Peak e i := f.hi
    have r : Col.Peak e j := by rw [show j=i from y.high_eq]; exact y
    have w : Col.Peak c h := measured _ _
    let k := Parity.orient b (disp p q)
    have d : Data b p q v k h j (c.coeff h) (e.coeff j) (c.coeff (h-1))
        (e.coeff (j-1)) (x.coeff (j+1)) := by
      refine ⟨⟨⟨w.cap,rfl⟩,rfl⟩,⟨⟨r.cap,rfl⟩,rfl⟩,?_,coeff_ne w,coeff_ne r⟩
      rw [incoming,show changeDir p q=false by simp [changeDir,z.same,Crest.flip]]
      change Mark (T k*(T (-k)*leadX b q v)+_) _ _
      rw [← mul_assoc,← T_add,add_neg_cancel,T_zero,one_mul]
      exact ⟨l,rfl⟩
    obtain ⟨_,_,_,_,a⟩ := d.route z.reduced z.drop z.finish (finish_output g)
    refine ⟨a.budgeted,?_⟩
    intro t y
    change x.coeff (j+1)=0 at t
    rw [t] at d
    exact d.paired_third z.reduced z.drop z.finish (finish_output g) y
  exact .inl l

theorem kernel_test (g : Kernel w) (r : FreeGroup.IsReduced w) (b : Bool) :
    ∃ (u : Walk) (p q : Parity.Letter) (v : Walk), w=u++p::q::v ∧
      Terminal b u p q v ∧ p.2=q.2 ∧ peakTest b p q v := by
  obtain ⟨u,i,l,v,rfl,e⟩ := terminal g r b
  exact ⟨u,i,l,v,rfl,e,e.same,last_peak e g⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath

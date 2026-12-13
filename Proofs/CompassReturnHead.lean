import Proofs.CompassReturnRigid

/-! The coefficient restrictions at a competing head hold even without unit growth on the given word. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {v w : Walk} {k h j a t m n f : ℤ}

theorem alternative_data (u : succeeds b (q::w)=true) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (l : q≠p)
    (x : Jet (observed b (q::w)) h a m) (na : a≠0)
    (y : Jet (T k*(Parity.side b (point q w)).y+observed b (q::w)) j t n) (nt : t≠0)
    (bound : j<h) (g : Mark (leadX b q w+observed b (q::w)) (j+1) f) :
    let i := Parity.opposite p
    ∃ r, Data b i q w r h j a t m n f ∧
      FreeGroup.IsReduced (i::q::w) ∧ height b (i::q::w)<height b (q::w) ∧
      output (Y (i::q::w))=output (Y v) ∧
      errorAt b i q w=T k*(Parity.side b (point q w)).y+observed b (q::w) := by
  intro i
  have d : height b (i::q::w)<height b (q::w) := by
    rw [show i=Parity.opposite p from rfl,rival_height e,same_height e]; exact rises c
  have z := rival_reduced (succeeds_reduced u) l
  have s : i.2=q.2 := by
    by_contra v
    exact d.not_ge (switch_rise z v (rises u).le).le
  have a1 := (Descent.delayed d.le).1
  rw [straight_input s,(measured _ _).unique (x.mark.peak na)] at a1
  have a2 := (x.mark.peak na).neg.after y.mark.cap bound
  rw [add_neg_cancel_right] at a2
  have a3 := a2.shift (Parity.orient b (disp i q)-k)
  rw [← mul_assoc,← T_add,sub_add_cancel] at a3
  have a4 := a1.unique a3
  have a5 : errorAt b i q w=T k*(Parity.side b (point q w)).y+observed b (q::w) := by
    rw [errorAt,straight_input s,show Parity.orient b (disp i q)=k by omega]
  have a6 := output_prepend e (Parity.opposite p)
  rw [Descent.back] at a6
  let r := Parity.orient b (disp i q)
  refine ⟨r,⟨x,by rw [a5]; exact y,?_,na,nt⟩,z,d,a6,a5⟩
  rw [incoming,show changeDir i q=false by simp [changeDir,s,Crest.flip]]
  change Mark (T r*(T (-r)*leadX b q w)+_) _ _
  rw [← mul_assoc,← T_add,add_neg_cancel,T_zero,one_mul]
  exact g

theorem agreement (u : succeeds b (q::w)=true) (c : succeeds b (p::v)=true)
    (e : output (Y (q::w))=output (Y (p::v))) (l : q≠p)
    (x : Jet (observed b (q::w)) h 1 m)
    (y : Jet (T k*(Parity.side b (point q w)).y+observed b (q::w)) j 1 n)
    (bound : j<h) (g : Col.Cap (leadX b q w+observed b (q::w)) j) :
    5≤h-j ∧ 0≤m-n ∧ 5*(m-n)≤h-j+11 ∧
      (m=n → (h-j)%6=5 ∧
        (T k*(Parity.side b (point q w)).y+observed b (q::w)).coeff (j-2)=
          (observed b (q::w)).coeff (h-2)) := by
  have x0 : Mark (leadX b q w+observed b (q::w)) j _ := ⟨g,rfl⟩
  obtain ⟨r,d,z,a1,a2,a3⟩ := alternative_data u c e l x (by decide) y (by decide)
    bound (x0.pad (by omega))
  obtain ⟨v',s,rest,h',a4⟩ := d.route z a1 (succeeds_tail c) a2
  obtain ⟨i,o,k'⟩ := a4.bounds
  refine ⟨i,o,k',?_⟩
  rintro rfl
  obtain ⟨j',g',_⟩ := d.equal z a1 (succeeds_tail c) a2
  rw [a3] at g'
  exact ⟨j',g'⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.ReturnPath

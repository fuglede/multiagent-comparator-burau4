import Proofs.CompassSpacingTurn

/-! Remember the last same-sign displacement. Sign changes leave this memory unchanged. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

def remembers (v : Col) (h : ℤ) : Option ℤ → Prop
  | none => Safe v h 0 ∧ v.y=0
  | some i => Safe v h (1+i)

def next (last : Option ℤ) (d : Bool) (k : ℤ) : Option (Option ℤ) :=
  if d then if k= -1 then some last else none
  else if last.all (fun i => decide (k=i ∨ k≤ i-2)) then some (some k) else none

variable {v : Col} {h i j k s m n a r : ℤ}

theorem init (x : v.x=0) (y : v.y=0) (c : Mark v.c h 1) :
    remembers (Col.step v) (h+1) none := by
  have f : UnitRise.defect v=v.c := by rw [UnitRise.defect,y,mul_zero,zero_add]
  have z : (Col.step v).y=0 := x
  have t := step_mark c (show Col.Cap (UnitRise.defect v) h by rw [f]; exact c.cap)
  obtain ⟨m,e⟩ := jet t
  refine ⟨⟨h+1,m,m,0,1,e,by rw [residueAt,z,mul_zero,zero_add]; exact e,?_,
    le_rfl,.inl rfl,le_rfl,by omega,by omega,fun _ => ⟨z,rfl,by decide⟩⟩,z⟩
  rw [update_x,f,neg_zero]
  have g : Mark (-(T (-2)*v.c)) (-2+h) (-1) := by
    obtain ⟨_,u⟩ := jet (c.shift (-2))
    exact (ReturnPath.negative u).mark
  exact Balance.pad g (by omega)

theorem start (p : Parity.Letter) (b : Bool) :
    remembers (Parity.side b (point p [])) (height b [p]) none := by
  rw [point_start,first_rise,Descent.height,(observed_empty _).high_eq]
  cases b
  · exact init (v:=Gate.origin) rfl rfl mark_one
  simp only [Parity.side,ite_true,dual_step]
  obtain ⟨u,t,_⟩ := start_side true
  apply init u t
  simpa [Parity.side,Gate.origin,Col.dual] using Mark.of_top (top_T 1)

theorem Safe.switch (d : Safe v h s) : Safe (Col.step (pivot true (-1) v)) (h+1) s := by
  obtain ⟨_,_,_,_,_,f⟩ := d
  exact ⟨_,_,_,_,_,f.turn⟩

theorem Safe.straight (d : Safe v h s) (g : v.y=0 ∨ 1+k=s ∨ 1+k≤s-2) :
    Safe (Col.step (pivot false k v)) (h+1) (1+k) := by
  obtain ⟨j,m,n,a,r,f⟩ := d
  rcases f.le.eq_or_lt with l|l
  · exact f.again (.inr l)
  rcases g with g|g|g
  · have z := f.err.mark.peak (by decide)
    rw [residueAt,g,mul_zero,zero_add] at z
    exact (l.ne (z.unique (f.c.mark.peak (by decide)))).elim
  · exact f.again (.inl g)
  exact ⟨_,_,_,_,_,f.spaced l g⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Spacing

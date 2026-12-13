import Proofs.CompassModesRun

/-! Powers in which either of the first two incoming entries dominates. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {q : Modulus} {v : Col} {f g p h k i j a b : ℤ}
variable {n : ℕ}

theorem long_mark : Mark (T 1+T (-1)) 1 1 :=
  smaller (Mark.of_top (top_T 1)) (peak_T (-1)).cap (by decide)

theorem left_run (x : Col.Peak v.x i) (y : Col.Cap v.y (i-2)) (c : Col.Cap v.c (i-2))
    (l : 4≤n) (d : q.val ∣ (n:ℤ)) : Full q (Col.run n v) := by
  have t := coeff_ne x
  have m : Mark v.x i _ := ⟨x.cap,rfl⟩
  have r : Mark (Col.plus v) i _ :=
    smaller (smaller m (y.shift 1) (by omega)) (long_mark.cap.mul c) (by omega)
  have s : Mark (Col.flat v) i _ :=
    smaller (smaller m y (by omega)) (slope_mark.cap.mul c) (by omega)
  have z := minus_bound (v:=v) x.cap (y.mono (by omega)) (c.mono (by omega))
  exact ⟨_,_,_,_,create r s (z.mono (by omega)) t t l,by omega,
    .inl ⟨by rwa [add_sub_cancel_right],mul_self_pos.mpr t⟩⟩

theorem right_frame (y : Col.Peak v.y i) (x : Col.Cap v.x (i-1)) (c : Col.Cap v.c (i-1))
    (l : 4≤n) : Frame (Col.run n v) (↑n+(1+i)) i (v.y.coeff i) (v.y.coeff i) := by
  have t := coeff_ne y
  have m : Mark v.y i _ := ⟨y.cap,rfl⟩
  apply create _ _ _ t t l
  · rw [Col.plus,add_comm v.x]
    exact smaller (smaller (m.shift 1) x (by omega)) (long_mark.cap.mul c) (by omega)
  · rw [Col.flat,add_comm v.x]
    exact smaller (smaller m x (by omega)) (slope_mark.cap.mul c) (by omega)
  apply minus_bound
  · exact x.mono (by omega)
  · exact y.cap.mono (by omega)
  exact c.mono (by omega)

theorem right_run (y : Col.Peak v.y i) (x : Col.Cap v.x (i-1)) (c : Col.Cap v.c (i-1))
    (l : 4≤n) : Safe (Col.run n v) :=
  ⟨_,_,_,_,right_frame y x c l,by omega⟩

theorem right_sep {v : Col} (p : Mark (Col.plus v) (1+i) a)
    (q : Mark (Col.flat v) i a) (t : a≠0) (n : ℕ)
    (r : Strong (T (-1)*Col.plus v - spread*Col.flat v) (i-2)) :
    Sep (Col.run n v) (↑n+(1+i)) i := by
  rw [Sep,plus_run,flat_run,← mul_assoc,← T_add,show i-(↑n+(1+i))+↑n= -1 by omega]
  have z := p.shift (-1)
  rw [show -1+(1+i)=i by omega] at z
  exact ⟨⟨_,(z.add q).peak (by omega),by omega⟩,r⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes

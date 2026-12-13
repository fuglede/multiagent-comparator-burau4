import Proofs.CompassModesTransport

/-! Construct a frame by applying a power, allowing the two incoming degrees to be unrelated. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity Descent Leading Excess UnitRise GapOrder Continuation Mismatch ReturnPath
noncomputable section

variable {q : Modulus} {v : Col} {f g p h k i j a b : ℤ}
variable {n : ℕ}

theorem create (r : Mark (Col.plus v) p a) (q : Mark (Col.flat v) f b)
    (t : Col.Cap (Col.minus v) (f+1)) (na : a≠0) (nb : b≠0) (l : 4≤n) :
    Frame (Col.run n v) ((n:ℤ)+p) f a b := by
  constructor
  · rw [plus_run]; exact r.shift _
  · rw [flat_run]; exact q
  · rw [minus_run]; exact (t.shift (-(n:ℤ))).mono (by omega)
  · exact na
  exact nb

theorem minus_bound (r : Col.Cap v.x i) (q : Col.Cap v.y (i+1)) (t : Col.Cap v.c i) :
    Col.Cap (Col.minus v) i := by
  have z := (peak_T 1).add (peak_T (-1)).cap (by decide)
  exact (r.add (q.shift (-1)) (j:=i) le_rfl (by omega)).add
    ((z.shift (-1)).cap.mul t) le_rfl (by omega)

theorem switched (e : Frame v p f a b) (u : Legal q v p f a b)
    (w : Mark v.y j k) (nk : k≠0) (l : 4≤n) :
    Frame (Col.run n (Col.change (-2) v)) ((n:ℤ)+(f+2)) (2+j) b k := by
  obtain ⟨i,t,r⟩ := e.bounds u
  have h := r.y.unique (w.peak nk)
  subst t
  have x := r.x.cap.shift (-2)
  have c := r.cy
  have d := r.xy
  apply create e.plus_mark _ _ e.eb nk l
  · simp only [Col.flat,change,neg_neg]
    exact smaller (smaller (w.shift 2) x (by omega)) (slope_mark.cap.mul c) (by omega)
  apply minus_bound
  · simp only [change,neg_neg]; exact (w.shift 2).cap.mono (by omega)
  · exact x.mono (by omega)
  exact c.mono (by omega)

def Active (q : Modulus) (v : Col) := ∃ p f a b, Frame v p f a b ∧ Legal q v p f a b
def Safe (v : Col) := ∃ p f a b, Frame v p f a b ∧ 4≤p-f
def Full (q : Modulus) (v : Col) := ∃ p f a b, Frame v p f a b ∧ 4≤p-f ∧ Legal q v p f a b

theorem Full.safe (h : Full q v) : Safe v := by
  obtain ⟨_,_,_,_,e,l,_⟩ := h
  exact ⟨_,_,_,_,e,l⟩

theorem Full.active (h : Full q v) : Active q v := by
  obtain ⟨_,_,_,_,e,_,u⟩ := h
  exact ⟨_,_,_,_,e,u⟩

theorem Active.switch (t : Active q v) (l : 4≤n) (d : q.val ∣ (n:ℤ)) :
    Active q (Col.run n (Col.change (-2) v)) := by
  obtain ⟨p,f,a,b,e,u⟩ := t
  by_cases h : p-f≤2
  · obtain ⟨c,r,m⟩ := e.y_small u h
    exact ⟨_,_,_,_,switched e u r (right_ne_zero_of_mul m.ne') l,.inl ⟨by rwa [show (n:ℤ)+(f+2)-(2+f)=n by omega],m⟩⟩
  have y := e.y_high (by omega)
  refine ⟨_,_,_,_,switched e u y (neg_ne_zero.mpr e.ua) l,?_⟩
  rw [show 2+(p-2)=p by omega]
  rcases u with ⟨z,m⟩|⟨z,m⟩|⟨z,s⟩
  · exact .inr (.inl ⟨by convert dvd_sub d z using 1; omega,by rw [mul_neg,mul_comm]; omega⟩)
  · exact .inl ⟨by convert dvd_sub d z using 1; omega,by rw [mul_neg,mul_comm]; omega⟩
  have := q.separate z
  exact .inr (.inr ⟨by convert dvd_sub d z using 1; omega,e.sep_run (by omega) s n⟩)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Modes

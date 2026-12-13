import Proofs.CompassBalanceGap

/-! Combining the two gap updates preserves strict comparison of widths. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest
noncomputable section

open Gate
variable {v : Col} {h i k : ℤ} {r s : Offset} {d : Bool}

theorem Shape.step (a : Shape v h r) (t : clear d k r) :
    Shape (Col.step (pivot d k v)) (h+growth d k r) (next d k r) := by
  refine ⟨a.level t,?_⟩
  cases d
  · change Col.Peak (T (-k)*v.x) (h+growth false k r+(-k-growth false k r))
    rw [show h+growth false k r+(-k-growth false k r)= -k+h by omega]
    exact a.1.x.shift _
  cases r
  · change T (-k)*v.y = 0
    rw [show v.y=0 from a.2,mul_zero]
  rename_i i
  let g := growth true k (some i)
  change Col.Peak (T (-k)*v.y) (h+g+(i-k-g))
  rw [show h+g+(i-k-g)= -k+(h+i) by omega]
  exact (show Col.Peak v.y (h+i) from a.2).shift _

def Tracks (v : Col) (r s : Offset) :=
  Paired v ∧ (∃ h, Shape v h r) ∧ (∃ i, Shape v.dual i s)

theorem Tracks.step (a : Tracks v r s) (t : clear d k r) (w : clear d (-k) s) :
    Tracks (Col.step (pivot d k v)) (next d k r) (next d (-k) s) := by
  obtain ⟨⟨j,l,m,n,x,y,u,z,g⟩,⟨h,p⟩,⟨i,q⟩⟩ := a
  have b := p.step t
  have c := q.step w
  refine ⟨?_,⟨_,b⟩,by rw [dual_step,dual_pivot]; exact ⟨_,c⟩⟩
  have hj := p.1.c.unique x.c
  have il := q.1.c.unique y.c
  have e := growth_pos d k r
  have f := growth_pos d (-k) s
  unfold Paired
  rw [dual_step,dual_pivot]
  cases d
  · exact ⟨_,_,_,_,b.1,c.1,x.x.cap.shift (-k),y.x.cap.shift (- -k),by omega⟩
  exact ⟨_,_,_,_,b.1,c.1,u.shift (-k),z.shift (- -k),by omega⟩

theorem tracks_start : Tracks (Col.step origin) none none := by
  obtain ⟨_,_,a,b,_⟩ := Span.start (by decide : 0<1)
  rw [run_succ,run_zero] at a b
  exact ⟨paired_of_state a b,⟨_,⟨a.x,a.c⟩,rfl⟩,⟨_,⟨b.x,b.c⟩,
    show invert 0=0 from map_zero _⟩⟩

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Balance

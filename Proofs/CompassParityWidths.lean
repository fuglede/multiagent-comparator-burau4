import Proofs.CompassParitySigns

/-! Successful scans at both ends remove the need to know the signs in advance. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

open NormalizedReflectionFrame

def complete (w : Walk) := succeeds false w && succeeds true w

variable {p q : Letter} {v w : Walk}

theorem complete_tail (a : complete (p::w)=true) : complete w=true := by
  obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp a
  exact Bool.and_eq_true_iff.mpr ⟨succeeds_tail r,succeeds_tail s⟩

theorem complete_pair (a : complete (p::w)=true) : Balance.Paired (point p w) := by
  induction w generalizing p with
  | nil => rw [point_start]; exact tracks_start.1
  | cons q w ih =>
    obtain ⟨h,i,m,n,x,y,r,s,z⟩ := ih (complete_tail a)
    obtain ⟨u,t⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp u
    obtain ⟨_,f⟩ := Option.isSome_iff_exists.mp t
    obtain ⟨c,g,_,rfl⟩ := report_prev e
    obtain ⟨d,k,_,rfl⟩ := report_prev f
    have j := ((report_sound g).1.c.peak (report_sound g).1.ne).unique x.c
    have l := ((report_sound k).1.c.peak (report_sound k).1.ne).unique y.c
    have w₁ := predict_rise (changeDir p q) (orient false (disp p q)) c
    have w₂ := predict_rise (changeDir p q) (orient true (disp p q)) d
    have s₁ := same_level (report_sound e).1
    have s₂ := same_level (report_sound f).1
    have advance {v : Col} {h' i' k : ℤ} {d : Bool}
        (r₁ : LevelAt (Col.step (pivot d k v)) h')
        (r₂ : LevelAt (Col.step (pivot d k v)).dual i')
        (hx : LevelAt v h) (hy : LevelAt v.dual i)
        (mr : Col.Cap v.y m) (nr : Col.Cap v.dual.y n)
        (t₁ : h < h') (t₂ : i < i') : Balance.Paired (Col.step (pivot d k v)) := by
      unfold Balance.Paired
      rw [dual_step,dual_pivot] at r₂ ⊢
      cases d
      · exact ⟨_,_,_,_,r₁,r₂,hx.x.cap.shift (-k),hy.x.cap.shift (- -k),by omega⟩
      exact ⟨_,_,_,_,r₁,r₂,mr.shift (-k),nr.shift (- -k),by omega⟩
    rw [point_move] at s₁ s₂ ⊢
    exact advance s₁ s₂ x y r s (j ▸ w₁) (l ▸ w₂)


theorem complete_readable (a : complete w=true) : Readable (Y w) := by
  induction w with
  | nil => rw [show Y []=1 from map_one exchange]; exact .one
  | cons p w ih =>
    obtain ⟨i,d⟩ := p
    have g := complete_pair a
    change Balance.Paired (frontCol i (sign d) (Y ((i,d)::w))) at g
    rw [Y_cons] at g ⊢
    exact .cons (ih (complete_tail a)) g (by cases d <;> decide)

theorem complete_unique (a : complete v=true) (c : complete w=true)
    (r : FreeGroup.IsReduced v) (s : FreeGroup.IsReduced w)
    (e : rho (foldFree (Y v))=rho (foldFree (Y w))) : v=w :=
  recover_walk r s (complete_readable a) (complete_readable c) (output_equal e)

def ties : Walk := [(11,false),(6,false),(2,false),(0,false),(0,false)]

/-- The upper end first adds two negative coefficients and then subtracts one unit. -/
example : Balance.passed ties=false ∧ complete ties=true ∧
    report false (11,false) [(6,false),(2,false),(0,false),(0,false)] =
      some ⟨⟨6,-1⟩,⟨0,2⟩⟩ := by decide
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

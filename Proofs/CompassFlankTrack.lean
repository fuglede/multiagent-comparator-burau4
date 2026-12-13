import Proofs.CompassPoleSuffix

/-! The orbit of the last coordinate, with the trivial column singled out. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven
noncomputable section

def seed : Coord := (0,1)

inductive Track : Coord → Prop
  | start : Track seed
  | move {p} (i : ℤ) (h : Track p) : Track (turn i p)
  | flip {p} (h : Track p) : Track (mirror p)

inductive Layer : Coord → Prop
  | start : Layer (mirror seed)
  | step {p} (h : Layer p) (i : ℤ) (hi : i≠0) : Layer (mirror (turn i p))

theorem Track.form {p : Coord} (h : Track p) :
    p=seed ∨ ∃ i q, Layer q ∧ p=turn i q := by
  induction h with
  | start => exact .inl rfl
  | move i _ ih =>
    rcases ih with rfl|⟨j,q,a,rfl⟩
    · left; simp [turn,seed]
    · exact .inr ⟨i+j,q,a,turn_turn _ _ _⟩
  | flip _ ih =>
    rcases ih with rfl|⟨i,q,a,rfl⟩
    · exact .inr ⟨0,_,.start,(turn_zero _).symm⟩
    by_cases hi : i=0
    · rw [hi,turn_zero]
      cases a with
      | start => exact .inl (mirror_twice _)
      | step b j _ => exact .inr ⟨j,_,b,mirror_twice _⟩
    exact .inr ⟨0,_,a.step i hi,(turn_zero _).symm⟩

theorem Layer.width {p : Coord} (h : Layer p) : ∃ i j, EndsPair p i j 1 := by
  induction h with
  | start =>
    obtain ⟨_,b,_,e⟩ := ends_reflection
    refine ⟨1,1,?_⟩
    have hh : mirror seed = (B 0,P) := by simp [seed,mirror]
    rw [hh]
    exact ⟨b,e⟩
  | step _ i hi ih =>
    obtain ⟨_,_,a⟩ := ih
    exact ⟨_,_,a.step hi (by omega)⟩

theorem Layer.high {p : Coord} (h : Layer p) :
    ∃ a k n : ℤ, 0 < k ∧ Top p.1 n a k ∧ Top p.2 n (-a) k := by
  obtain ⟨r,b,c,e⟩ := reflection
  induction h with
  | start =>
    rw [show mirror seed = (B 0,P) by simp [mirror,seed]]
    exact ⟨-1,1,1,by decide,b,e⟩
  | step _ i hi ih =>
    obtain ⟨a,k,n,hk,f,g⟩ := ih
    have x := row r b f g hi
    have y := row c e f g hi
    simp only [neg_one_mul,one_mul] at x y
    refine ⟨_,_,_,?_,x,?_⟩
    · unfold loss; split <;> omega
    · simpa only [mirror,turn,neg_ite,neg_neg] using y

end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Flank

import Proofs.CompassDescentDrop

/-! As the first end falls, the other end rises by exactly one. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {v : Col} {w : Walk} {p q : Parity.Letter}

theorem dual_dual (v : Col) : v.dual.dual=v := by
  have inv (f : R) : invert (invert f)=f := by ext i; simp [invert_apply]
  simp [Col.dual,inv,← mul_assoc]

theorem dual_other (b : Bool) (v : Col) : (Parity.side b v).dual=Parity.side (!b) v := by
  cases b
  · rfl
  exact dual_dual v

theorem incoming_c (b : Bool) (p q : Parity.Letter) (w : Walk) :
    (incoming b p q w).c=observed b (q::w) := by
  rw [c_point,incoming]
  cases changeDir p q <;> rfl

theorem incoming_step (b : Bool) (p q : Parity.Letter) (w : Walk) :
    Col.step (incoming b p q w)=Parity.side b (point p (q::w)) := by
  rw [point_move,side_move]; rfl

theorem drop_iff :
    height b (p::q::w)<height b (q::w) ↔
      Col.Cap ((incoming b p q w).y+observed b (q::w)) (height b (q::w)-2) := by
  have f : Col.Peak (incoming b p q w).c (height b (q::w)) := by
    rw [incoming_c]; exact measured _ _
  have g := falls_iff f
  rw [incoming_step,incoming_c,← c_point,Col.Cap,
      show (observed b (p::q::w)).degree=_ from measured _ _,WithBot.coe_le_coe] at g
  rw [← g]; omega

theorem side_cap (u : holds q w) (b : Bool) (k : ℤ) :
    let z := pivot false k (Parity.side b (point q w))
    ∃ m n, Col.Cap z.y m ∧ Col.Cap z.dual.y n ∧
      m+n<height b (q::w)+height (!b) (q::w) := by
  obtain ⟨i,j,m,n,x,y,r,s,t⟩ := u.paired
  have hi := x.c.unique (point_height false q w)
  have hj := y.c.unique (point_height true q w)
  dsimp only
  rw [dual_pivot,dual_other]
  cases b
  · exact ⟨_,_,r.shift k,s.shift (-k),by simp; omega⟩
  exact ⟨_,_,s.shift k,r.shift (-k),by simp; omega⟩


theorem transfer (r : FreeGroup.IsReduced (p::q::w)) (u : holds q w)
    (e : height b (p::q::w)<height b (q::w)) :
    p.2=q.2 ∧ height (!b) (p::q::w)=height (!b) (q::w)+1 := by
  have s : p.2=q.2 := by
    by_contra n
    exact e.not_ge (switch_rise r n (u b)).le
  have d : changeDir p q=false := by simp [changeDir,s,Crest.flip]
  have c := side_cap u b (Parity.orient b (disp p q))
  have g : Col.Peak (incoming b p q w).c (height b (q::w)) := by
    rw [incoming_c]; exact measured _ _
  have f : (incoming b p q w).dual = incoming (!b) p q w := by
    rw [incoming,incoming,dual_pivot,dual_other,show -Parity.orient b (disp p q)=
      Parity.orient (!b) (disp p q) by cases b <;> simp [Parity.orient]]
  have a : Col.Peak (incoming b p q w).dual.c (height (!b) (q::w)) := by
    rw [f,incoming_c]; exact measured _ _
  have t : Col.Cap (Col.step (incoming b p q w)).c (height b (q::w)-1) := by
    rw [incoming_step,← c_point]; exact (measured _ _).cap.mono (by omega)
  have z := unit_rise g a t (by rw [incoming,d]; exact c)
  rw [incoming_step,dual_other] at z
  exact ⟨s,(point_height _ _ _).unique z⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent

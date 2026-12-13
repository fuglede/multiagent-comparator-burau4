import Proofs.CompassDescentRebound

/-! The leading term forced by consecutive losses in the same direction. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance Parity
noncomputable section

variable {b : Bool} {r p q : Parity.Letter} {w : Walk}

theorem straight_agrees (s : r.2=p.2) (t : p.2=q.2)
    (u : height b w ≤ height b (q::w))
    (l : height b (r::p::q::w) ≤ height b (p::q::w)) :
    agrees b (Parity.orient b (bend r p q)) p q w := by
  let k := Parity.orient b (bend r p q)
  have f := (exposed u).2.shift k
  have g := (Descent.delayed l).2
  rw [copied s t,shifted_back s t u l] at g
  have e := g.add f.neg (j:=k+height b (q::w)-1) le_rfl (by omega)
  rw [mul_add,show ∀ x y z : R, x+y+ -(x+z)=y-z by intros; ring] at e
  exact e

theorem agrees_triple (a : agrees b (-1) p q w) : triple b p q w := by
  rw [agrees,refresh_c,add_sub_cancel_right] at a
  have c : Col.Peak (C' 0) 1 := ends_reflection.2.2.1.hi
  exact cap_cancel c a (by omega)

theorem switch_data (red : FreeGroup.IsReduced (r::p::w)) (n : r.2≠p.2) (b : Bool) :
    Parity.orient b (disp r p)≠0 ∧
    (incoming b r p w).y=T (Parity.orient b (disp r p))*leadX b p w := by
  have t := mt (FreeGroup.isReduced_cons_cons.mp red).1 n
  have d : changeDir r p=true := by
    cases a : r.2 <;> cases c : p.2 <;> simp [changeDir,Crest.flip,a,c,sign] at n ⊢
  constructor
  · simp only [Parity.orient,disp,power]
    split_ifs <;> omega
  rw [incoming,d]; rfl



theorem low_x (t : Col.Cap (leadX b p (q::w)) (height b (p::q::w)-1)) :
    agrees b (-1) p q w := by
  let d := observed b (p::q::w)
  let c := observed b (q::w)
  have f : Col.Cap (c-T 1*d) (height b (p::q::w)) := by
    have e : ∀ x y : R, C' 0*x + P*y-T 1*y=C' 0*x+y+T (-1)*y := by
      intro x y
      simp only [C',P,Sides.S,neg_zero,T_zero,mul_one]; ring
    have u : Col.Cap (C' 0) 1 := ends_reflection.2.2.1.hi.le
    have v := (measured b (p::q::w)).cap
    unfold c
    rw [← reflected b p (q::w),e]
    exact ((u.mul t).add v (by omega) le_rfl).add (v.shift (-1)) le_rfl (by omega)
  have h : height b (q::w) = 1+height b (p::q::w) := by
    have z := ((measured b (p::q::w)).shift 1).after f (by omega)
    unfold c d at z
    rw [sub_add_cancel] at z
    exact (measured _ _).unique z
  have g := f.neg.shift (-1)
  rw [neg_sub,mul_sub,← mul_assoc,← T_add,neg_add_cancel,T_zero,one_mul] at g
  exact g.mono (by omega)

theorem switch_positive (red : FreeGroup.IsReduced (r::p::q::w)) (n : r.2≠p.2)
    (l : height b (r::p::q::w) ≤ height b (p::q::w))
    (h : 0<Parity.orient b (disp r p)) : triple b p q w := by
  have f := (Descent.delayed l).1
  rw [(switch_data red n b).2] at f
  apply agrees_triple
  apply low_x
  exact cap_cancel (peak_T _) f.cap (by omega)
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Descent

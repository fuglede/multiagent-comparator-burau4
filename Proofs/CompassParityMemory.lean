import Proofs.CompassParityAlphabet

/-! One signed index difference suffices at each end of an ascent column. -/
namespace Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
open Matrix Seven Col Crest Balance
noncomputable section

abbrev State := Option (ℤ × Bool)

def Safe (D : ℤ) : State → Prop
  | none => True
  | some (d,s) => s = true ∨ D+d ≠ 1

def next (D : ℤ) : State → State
  | none => some (D,false)
  | some (d,false) => if 1<D+d then some (d,true) else some (D,false)
  | some (d,true) => if d<D then some (d,false) else some (D,false)

def Record (v : Col) (h j a : ℤ) : State → Prop
  | none => v.y=0
  | some (d,false) => ∃ b, Mark v.y (h+2*j+d-1) b ∧ a*b<0
  | some (d,true) => ∃ b, Mark v.y (h+2*j-d) b ∧ 0<a*b

def Memory (v : Col) (h j : ℤ) (s : State) := ∃ a, Face v h a ∧ Record v h j a s

variable {v : Col} {h i j a b : ℤ} {s : State}

theorem Memory.level (m : Memory v h j s) : LevelAt v h := by
  obtain ⟨_,f,_⟩ := m
  exact same_level f

theorem reset (f : Face v h a) (u : Col.Cap (T (-(i+j))*v.y) (h-1)) :
    Memory (Col.step (pivot false (-(i+j)) v)) (h+1) i (some (j-i,false)) := by
  have g := Crest.lower (v:=pivot false (-(i+j)) v) u f.c f.ne
  refine ⟨_,g,?_⟩
  rw [Record,show h+1+2*i+(j-i)-1 = - -(i+j)+h by omega]
  refine ⟨_,f.x.shift _,?_⟩
  rw [mul_neg,neg_lt_zero]; exact mul_self_pos.mpr f.ne


theorem Memory.advance (m : Memory v h j s) (e : Safe (j-i) s) :
    ∃ l, h < l ∧ Memory (Col.step (pivot false (-(i+j)) v)) l i (next (j-i) s) := by
  obtain ⟨a,f,z⟩ := m
  cases s with
  | none =>
    rw [Record] at z
    exact ⟨_,by omega,reset f (by rw [z,mul_zero]; exact cap_zero _)⟩
  | some p =>
    obtain ⟨d,r⟩ := p
    cases r
    · simp [Safe] at e
      obtain ⟨b,y,n⟩ := z
      have w := y.shift (-(i+j))
      rw [next]
      split
      · have nb : b≠0 := by intro hb; rw [hb,mul_zero] at n; omega
        have g := higher (v:=pivot false (-(i+j)) v) w f.c nb (by omega)
        refine ⟨_,by omega,_,g,?_⟩
        rw [Record,show -(i+j)+(h+2*j+d-1)+1+2*i-d = - -(i+j)+h by omega]
        exact ⟨_,f.x.shift _,by rw [mul_neg,mul_comm b]; omega⟩
      exact ⟨h+1,by omega,reset f (w.cap.mono (by omega))⟩
    obtain ⟨b,y,n⟩ := z
    have w := y.shift (-(i+j))
    rw [next]
    split
    · have nb : b≠0 := by intro hb; rw [hb,mul_zero] at n; omega
      have g := higher (v:=pivot false (-(i+j)) v) w f.c nb (by omega)
      refine ⟨_,by omega,_,g,?_⟩
      rw [Record,show -(i+j)+(h+2*j-d)+1+2*i+d-1 = - -(i+j)+h by omega]
      exact ⟨_,f.x.shift _,by rw [mul_neg,mul_comm b]; omega⟩
    by_cases q : -(i+j)+(h+2*j-d)=h
    · rw [q] at w
      have g := face (v:=pivot false (-(i+j)) v) w f.c (reinforce n)
      refine ⟨_,by omega,_,g,?_⟩
      rw [Record,show h+1+2*i+(j-i)-1 = - -(i+j)+h by omega]
      refine ⟨_,f.x.shift _,?_⟩
      rw [mul_neg,neg_lt_zero,add_mul,mul_comm b]
      exact add_pos (mul_self_pos.mpr f.ne) n
    exact ⟨h+1,by omega,reset f (w.cap.mono (by omega))⟩
end
end Burau4.Compass.Signal.Band.Spectrum.Incidence.Parity

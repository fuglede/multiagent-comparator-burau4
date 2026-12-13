import Proofs.CompassVertexNest

/-! Encode the successive vertex choices in an integral pair. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

open Matrix

def evolve : Bool → ℤ × ℤ → ℤ × ℤ
  | false, (p,q) => (2*p,q)
  | true, (p,q) => (10*p+12*q,-6*p-7*q)

def valid (v : ℤ × ℤ) := ∃ a b : ℤ, v.1=4*a ∧ v.2=2*b+1

theorem valid.next {v : ℤ × ℤ} (h : valid v) (d : Bool) : valid (evolve d v) := by
  obtain ⟨p,q⟩ := v
  obtain ⟨a,b,rfl,rfl⟩ := h
  cases d
  · exact ⟨2*a,b,by simp [evolve]; omega⟩
  · exact ⟨10*a+6*b+3,-12*a-7*b-4,by simp [evolve]; omega⟩

theorem decode {v w : ℤ × ℤ} (h : valid v) (k : valid w) {d e : Bool} {s t : ℤ}
    (hs : s ≠ 0)
    (hp : s*(evolve d v).1 = t*(evolve e w).1)
    (hq : s*(evolve d v).2 = t*(evolve e w).2) :
    d=e ∧ s*v.1=t*w.1 ∧ s*v.2=t*w.2 := by
  have he : (evolve d v).1 * (evolve e w).2 = (evolve e w).1 * (evolve d v).2 := by
    apply mul_left_cancel₀ hs
    linear_combination (evolve e w).2 * hp - (evolve e w).1 * hq
  obtain ⟨p,q⟩ := v
  obtain ⟨r,z⟩ := w
  have hd : d=e := by
    obtain ⟨a,b,rfl,rfl⟩ := h
    obtain ⟨c,f,rfl,rfl⟩ := k
    cases d <;> cases e <;> try rfl
    all_goals simp only [evolve] at he; ring_nf at he; omega
  subst e
  refine ⟨rfl,?_⟩
  cases d <;> simp only [evolve] at hp hq
  · constructor <;> nlinarith
  · constructor <;> nlinarith



def code (j : ℤ) : List Bool → ℤ × ℤ
  | [] => (-4*(j+1),4*j+1)
  | d::l => evolve d (code j l)

theorem code_valid (j : ℤ) (l : List Bool) : valid (code j l) := by
  induction l with
  | nil => exact ⟨-(j+1),2*j,by simp [code]; omega⟩
  | cons d l ih => exact ih.next d

theorem code_inj {i j s t : ℤ} {l r : List Bool} (hs : s ≠ 0) (hl : l.length=r.length)
    (hp : s*(code i l).1=t*(code j r).1) (hq : s*(code i l).2=t*(code j r).2) :
    l=r ∧ i=j ∧ s=t := by
  induction l generalizing r with
  | nil =>
    cases r with
    | cons => simp at hl
    | nil =>
      simp only [code] at hp hq
      have h : s=t := by nlinarith
      subst t
      have := mul_left_cancel₀ hs hq
      exact ⟨rfl,by omega,rfl⟩
  | cons d l ih =>
    cases r with
    | nil => simp at hl
    | cons e r =>
      rw [code,code] at hp hq
      obtain ⟨rfl,h,k⟩ := decode (code_valid _ _) (code_valid _ _) hs hp hq
      obtain ⟨rfl,rfl,rfl⟩ := ih (by simpa using hl) h k
      exact ⟨rfl,rfl,rfl⟩
end
end Burau4.Compass.Signal.Band.Spectrum

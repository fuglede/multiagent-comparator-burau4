import Proofs.CompassVertexGroup

/-! Shortest spellings under conjugation by the vertex subgroup. -/
namespace Burau4.Compass.Signal.Band.Spectrum
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

def Related (f g : F2) := ∃ x ∈ H, f = x * g * x⁻¹

theorem related_self (f : F2) : Related f f := ⟨1,H.one_mem,by simp⟩

theorem Related.trans {f g h : F2} (a : Related f g) (b : Related g h) : Related f h := by
  obtain ⟨x,hx,rfl⟩ := a
  obtain ⟨y,hy,rfl⟩ := b
  exact ⟨x*y,H.mul_mem hx hy,by simp only [mul_assoc,mul_inv_rev]⟩

structure Short (f : F2) (l : List Letter) : Prop where
  rel : Related f (prod l)
  bound : ∀ r, Related f (prod r) → l.length ≤ r.length

theorem shortest {f : F2} (h : f ∈ H) : ∃ l, Short f l := by
  classical
  have he : ∃ n, ∃ l, Related f (prod l) ∧ l.length = n := by
    obtain ⟨l,rfl⟩ := represent h
    exact ⟨_,l,related_self _,rfl⟩
  obtain ⟨l,a,b⟩ := Nat.find_spec he
  exact ⟨l,a,fun r h => b.symm ▸ Nat.find_min' he ⟨r,h,rfl⟩⟩

variable {f : F2} {l : List Letter}

theorem Short.rotate {p q : List Letter} (a : Short f (p++q)) : Short f (q++p) := by
  have he : Related (prod (p++q)) (prod (q++p)) := by
    refine ⟨prod p,prod_mem _,?_⟩
    rw [prod_append,prod_append,← mul_assoc,mul_inv_cancel_right]
  exact ⟨a.rel.trans he,fun r h => by simpa [add_comm] using a.bound r h⟩

theorem Short.nz (a : Short f l) (d : Bool) : (d,0) ∉ l := by
  intro hm
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hm
  have he : prod (p++(d,0)::q) = prod (p++q) := by
    rw [prod_append,prod_cons,zpow_zero,one_mul,prod_append]
  have hl := a.bound (p++q) (he ▸ a.rel)
  simp at hl

def Apart (l : List Letter) := ∀ (p q : List Letter) (d : Bool) (i j : ℤ),
  l ≠ p ++ (d,i)::(d,j)::q

theorem Short.apart (a : Short f l) : Apart l := by
  rintro p q d i j rfl
  have he : prod (p++(d,i)::(d,j)::q) = prod (p++(d,i+j)::q) := by
    rw [prod_append,prod_append,prod_cons,prod_cons,prod_cons,zpow_add,mul_assoc]
  have hl := a.bound (p++(d,i+j)::q) (he ▸ a.rel)
  simp at hl

theorem Apart.tail {a : Letter} (h : Apart (a::l)) : Apart l := by
  rintro p q d i j rfl
  exact h (a::p) q d i j rfl

theorem Short.wrap {d : Bool} {i : ℤ} (a : Short f ((d,i)::l)) (hn : l ≠ []) :
    ∀ p j, (d,i)::l ≠ p ++ [(d,j)] := by
  rintro (_|⟨b,p⟩) j he
  · exact hn (List.cons.inj he).2
  obtain ⟨rfl,rfl⟩ := List.cons.inj he
  have h := Short.rotate (p := [(d,i)]++p) (q := [(d,j)]) (f := f) (by simpa using a)
  exact h.apart [] p d j i rfl

end
end Burau4.Compass.Signal.Band.Spectrum

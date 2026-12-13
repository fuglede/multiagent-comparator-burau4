import Proofs.CompassSignalSlope

/-! A row has one distinguished entry modulo P and it records an exact integer modulo P². -/
namespace Burau4.Compass.Signal
open LaurentPolynomial TurnCollection TurnCollection.Sides TurnDegrees TurnCollection.Interior
noncomputable section

abbrev Row := Fin 3 → R

structure Peak (v : Row) (c : Fin 3) (e : ℤ) : Prop where
  main : ∃ f : R, v c = T e + P^2 * f
  other : ∀ j, j ≠ c → P ∣ v j

variable {a b : Row} {c d : Fin 3} {e f : ℤ}

theorem Peak.unique (h : Peak a c e) (g : Peak a c f) : e = f := by
  obtain ⟨_,u⟩ := h.main
  obtain ⟨_,v⟩ := g.main
  exact cube_jet (u.symm.trans v)

theorem Peak.first (h : Peak a c e) (g : Peak b d f) (hn : d ≠ c) (i : ℤ) :
    Peak (fun j => -P*a j + J*T i*b j) d (i+f) := by
  constructor
  · obtain ⟨m,hm⟩ := h.other d hn
    obtain ⟨n,hn⟩ := g.main
    refine ⟨-m + J*T i*n - T i*T f,?_⟩
    rw [hm,hn,T_add,J]
    ring
  · intro j hj
    obtain ⟨m,hm⟩ := g.other j hj
    exact ⟨-a j + J*T i*m,by rw [hm]; ring⟩

theorem Peak.second (h : Peak a c e) (g : Peak b d f) (hn : c ≠ d) (i : ℤ) :
    Peak (fun j => T (-i)*a j + P*b j) c (-i+e) := by
  constructor
  · obtain ⟨m,hm⟩ := h.main
    obtain ⟨n,hn⟩ := g.other c hn
    exact ⟨T (-i)*m+n,by rw [hm,hn,T_add]; ring⟩
  · intro j hj
    obtain ⟨m,hm⟩ := h.other j hj
    exact ⟨T (-i)*m+b j,by rw [hm]; ring⟩

theorem rows (i : ℤ) (X : M) :
    (forward i * X) 0 = X 1 ∧
    (forward i * X) 1 = (fun j => -P*X 0 j + J*T i*X 2 j) ∧
    (forward i * X) 2 = (fun j => T (-i)*X 0 j + P*X 2 j) ∧
    (backward i * X) 0 = (fun j => -P*X 1 j + J*T i*X 2 j) ∧
    (backward i * X) 1 = X 0 ∧
    (backward i * X) 2 = (fun j => T (-i)*X 1 j + P*X 2 j) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> funext j <;>
    simp [forward,backward,Matrix.mul_apply,Fin.sum_univ_three]

structure Peaks (X : M) (h : Fin 3) (s : Counts) : Prop where
  fst : Peak (X 0) h s.x
  snd : Peak (X 1) (h+1) s.y
  thd : Peak (X 2) (h+2) (-s.x-s.y)

theorem Peaks.forward_step {X : M} {h : Fin 3} {s : Counts} (p : Peaks X h s) (i : ℤ) :
    Peaks (forward i * X) (h+1) (up i s) := by
  obtain ⟨ha,hb,hc,_⟩ := rows i X
  constructor
  · rw [ha]; exact p.snd
  · rw [hb,add_assoc,show (1:Fin 3)+1 = 2 by decide]
    simpa [up,sub_eq_add_neg,add_assoc] using
      p.fst.first p.thd (by fin_cases h <;> decide) i
  · rw [hc,add_assoc,show (1:Fin 3)+2 = 0 by decide,add_zero]
    have he : -(up i s).x - (up i s).y = -i+s.x := by simp [up]; omega
    rw [he]
    exact p.fst.second p.thd (by fin_cases h <;> decide) i

theorem Peaks.backward_step {X : M} {h : Fin 3} {s : Counts} (p : Peaks X h s) (i : ℤ) :
    Peaks (backward i * X) (h-1) (down i s) := by
  obtain ⟨_,_,_,ha,hb,hc⟩ := rows i X
  constructor
  · rw [ha,show h-1 = h+2 by fin_cases h <;> decide]
    simpa [down,sub_eq_add_neg,add_assoc] using
      p.snd.first p.thd (by fin_cases h <;> decide) i
  · rw [hb,sub_add_cancel]; exact p.fst
  · rw [hc,show h-1+2 = h+1 by fin_cases h <;> decide]
    have he : -(down i s).x - (down i s).y = -i+s.y := by simp [down]; omega
    rw [he]
    exact p.snd.second p.thd (by fin_cases h <;> decide) i

end
end Burau4.Compass.Signal
